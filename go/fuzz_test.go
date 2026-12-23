package verifiedjson

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"math/rand"
	"reflect"
	"regexp"
	"strings"
	"testing"
	"unicode/utf8"
)

// paired matches text whose surrogate escapes all come in pairs, up to a last
// one that may still be unfinished.
var paired = regexp.MustCompile(`(?s)^(?:[^\\]|\\[^u]|\\u[^dD]|\\u[dD][0-7]|\\u[dD][89abAB][0-9a-fA-F]{2}\\u[dD][c-fC-F])*` +
	`(?:\\(?:u(?:[dD](?:[89abAB](?:[0-9a-fA-F](?:[0-9a-fA-F](?:\\(?:u[dD]?)?)?)?)?)?)?)?)?$`)

func jsonError(src string) error { return json.Unmarshal([]byte(src), &json.RawMessage{}) }

// Before Go 1.27 encoding/json said that input like 1e has a wrong space at its
// end, not that the end came too early.
var namesEnd = strings.Contains(jsonError("1e").Error(), "unexpected end")

// viable reports whether src could be the start of a document. encoding/json
// tells the end of the input from a wrong byte, but lets malformed Unicode by.
func viable(src []byte) bool {
	if namesEnd {
		if err := jsonError(string(src)); err != nil && !strings.Contains(err.Error(), "unexpected end") {
			return false
		}
	} else {
		// No document contains the byte 1, so it is the first error if src is fine.
		var e *json.SyntaxError
		if !errors.As(jsonError(string(src)+"\x01"), &e) || e.Offset <= int64(len(src)) {
			return false
		}
	}
	for s := src; len(s) > 0; {
		r, n := utf8.DecodeRune(s)
		if r == utf8.RuneError && n == 1 {
			if utf8.FullRune(s) {
				return false
			}
			break
		}
		s = s[n:]
	}
	return !bytes.Contains(src, []byte(`\u`)) || paired.Match(src)
}

// repeated returns where the first repeated key starts, in the first object of
// a valid document that has one, or -1.
func repeated(src []byte) int {
	type container struct {
		keys map[string]bool
		at   int
	}
	var open, all []*container
	for i := 0; i < len(src); i++ {
		switch src[i] {
		case '{', '[':
			c := &container{map[string]bool{}, -1}
			open, all = append(open, c), append(all, c)
		case '}', ']':
			open = open[:len(open)-1]
		case '"':
			start := i
			for i++; src[i] != '"'; i++ {
				if src[i] == '\\' {
					i++
				}
			}
			if !bytes.HasPrefix(bytes.TrimLeft(src[i+1:], " \t\r\n"), []byte(":")) {
				continue
			}
			var key string
			if err := json.Unmarshal(src[start:i+1], &key); err != nil {
				panic(err)
			}
			c := open[len(open)-1]
			if c.keys[key] && c.at < 0 {
				c.at = start
			}
			c.keys[key] = true
		}
	}
	for _, c := range all {
		if c.at >= 0 {
			return c.at
		}
	}
	return -1
}

// compare says how Parse and encoding/json differ on src: on the value, or on
// what is wrong with the input and where. It corrects for what encoding/json
// lets by.
func compare(src []byte) string {
	want, wantErr := reference(src)
	if err := json.Unmarshal(src, &json.RawMessage{}); err != nil && strings.Contains(err.Error(), "max depth") {
		if v, err := Parse(src); err == nil || v != nil {
			return "Parse takes a deeper value than encoding/json"
		}
		return ""
	}
	fromString, stringErr := ParseString(string(src))
	input := bytes.Clone(src)
	got, err := Parse(input)
	// Nothing in the value may still point into the input.
	for i := range input {
		input[i] = 'x'
	}
	if !reflect.DeepEqual(got, fromString) || !reflect.DeepEqual(err, stringErr) {
		return fmt.Sprintf("Parse gives %#v, %v but ParseString %#v, %v", got, err, fromString, stringErr)
	}
	var e *Error
	ok := false
	if err == nil {
		ok = wantErr == nil && reflect.DeepEqual(got, want) && viable(src) && repeated(src) < 0
	} else if errors.As(err, &e) && got == nil && e.Offset >= 0 && e.Offset <= len(src) {
		switch e.msg {
		case "unexpected end of JSON":
			ok = wantErr != nil && e.Offset == len(src) && viable(src)
		case "duplicate object key":
			ok = wantErr == nil && viable(src) && e.Offset == repeated(src)
		case "invalid JSON":
			ok = e.Offset < len(src) && viable(src[:e.Offset]) && !viable(src[:e.Offset+1])
		}
	}
	if ok {
		return ""
	}
	return fmt.Sprintf("got %#v, %v, encoding/json gives %#v, %v", got, err, want, wantErr)
}

// minimize cuts pieces out of src until nothing more can go.
func minimize(src []byte, fails func([]byte) bool) []byte {
	tries := 20000
	for before := -1; before != len(src) && tries > 0; {
		before = len(src)
		for size := max(1, len(src)/2); size > 0; {
			step := 1
			if len(src) > 1000 {
				step = size
			}
			for at := 0; at < len(src) && tries > 0; tries-- {
				less := append(bytes.Clone(src[:at]), src[min(at+size, len(src)):]...)
				if fails(less) {
					src = less
				} else {
					at += step
				}
			}
			if size > 8 {
				size = max(8, size/2)
			} else {
				size--
			}
		}
	}
	return src
}

func problem(src []byte) (found string) {
	defer func() {
		if r := recover(); r != nil {
			found = fmt.Sprint("panic: ", r)
		}
	}()
	return compare(src)
}

// check reports the smallest input that fails. The go command says which entry
// of the corpus led to it, and how to repeat it.
func check(t *testing.T, src []byte) {
	if problem(src) != "" {
		src = minimize(src, func(less []byte) bool { return problem(less) != "" })
		t.Fatalf("%.2000s\n  smallest input: %.1000q (%d bytes)", problem(src), src, len(src))
	}
}

// writer turns the fuzzer's bytes into decisions about a document, so that
// changing a byte changes the structure and not only the text. Without bytes
// every decision is 0, which ends the document.
type writer struct {
	choices []byte
	out     []byte
}

func (w *writer) pick(n int) int {
	if len(w.choices) == 0 {
		return 0
	}
	c := int(w.choices[0])
	w.choices = w.choices[1:]
	return c % n
}

func (w *writer) add(parts ...string) {
	for _, p := range parts {
		w.out = append(w.out, p...)
	}
}

func (w *writer) one(of []string) { w.add(of[w.pick(len(of))]) }

var (
	spaces   = []string{"", "", "", "", " ", "\n", "\t\r ", "  "}
	literals = []string{"0", "null", "true", "false", `""`, "[]", "{}", "[ ]", "{\n}"}
	numbers  = []string{"-0", "-0.0", "1", "-1", "10", "0.5", "1e5", "1E+05", "-1.50e-3", "1e999", "-1e-999", "9007199254740993",
		"123456789012345678901234567890", "1.7976931348623159e308", "4.9e-324", "0.1000000000000000055511151231257827"}
	names  = []string{"a", "b", "aa", "", "__proto__", "constructor", "é", "😀", "\n", "\x00", `"`, `\`, "/", "\ufeff", "\u2028", "\x7f", "0", "\uffff"}
	pieces = []string{"plain", "é", "€", "😀", "\u2028", "\u0080", "\ud7ff", "\ue000", "\U0010ffff", `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`, `\t`,
		`\u0000`, `\u001F`, `\u00e9`, `\u0800`, `\uD7ff`, `\uE000`, `\ud83d\ude00`, `\uDBFF\uDFFF`, `\\u0061`, `\u005cu0061`, `\u0022`}
	damage = []string{"[", "]", "{", "}", ",", ":", `"`, `\`, "0", "-", ".", "e", "+", "x", " ", "\n", "\x00", "\xc3", "\xed\xa0\x80", "\xf4\x90\x80\x80",
		"\xc0\xaf", "\xf0\x9f\x98", "\xff", "\xef\xbb\xbf", `\ud800`, `\udc00`, `\u12`, "NaN", "Infinity", "nul", "//", "'", `{"a":1,"\u0061":1}`, "1e999"}
)

// key writes a name in one of its many spellings.
func (w *writer) key() {
	w.add(`"`)
	for _, r := range names[w.pick(len(names))] {
		quoted, _ := json.Marshal(string(r))
		switch style := w.pick(4); {
		case style == 0:
			w.add(string(quoted[1 : len(quoted)-1]))
		case r > 0xffff:
			r -= 0x10000
			w.add(fmt.Sprintf(`\u%04x\u%04X`, 0xd800+r>>10, 0xdc00+r&0x3ff))
		case style == 1:
			w.add(fmt.Sprintf(`\u%04X`, r))
		default:
			w.add(fmt.Sprintf(`\u%04x`, r))
		}
	}
	w.add(`"`)
}

func (w *writer) value() {
	w.one(spaces)
	switch w.pick(10) {
	case 0:
		w.one(literals)
	case 1, 2:
		w.one(numbers)
	case 3:
		w.add(`"`)
		for n := w.pick(8); n > 0; n-- {
			w.one(pieces)
		}
		w.add(`"`)
	case 4, 5:
		w.add("[")
		for n := w.pick(6); n >= 0; n-- {
			w.value()
			if n > 0 {
				w.add(",")
			}
		}
		w.add("]")
	case 6, 7, 8:
		w.add("{")
		for n := w.pick(6); n >= 0; n-- {
			w.one(spaces)
			w.key()
			w.one(spaces)
			w.add(":")
			w.value()
			if n > 0 {
				w.add(",")
			}
		}
		w.add("}")
	case 9: // The same thing many times: deep, or with many entries.
		n := 1 + w.pick(256)*w.pick(8)
		switch w.pick(5) {
		case 0:
			w.add(strings.Repeat("[", n))
			w.value()
			w.add(strings.Repeat("]", n))
		case 1:
			w.add(strings.Repeat(`{"a":[0,`, n))
			w.value()
			w.add(strings.Repeat("]}", n))
		case 2:
			w.add("[", strings.Repeat("1,", n), "[]]")
		case 3:
			w.add(`"`, strings.Repeat(pieces[w.pick(len(pieces))], n), `"`)
		case 4:
			w.add("{")
			for i := range make([]int, n) {
				w.add(fmt.Sprintf(`"%d":%d,`, i, i))
			}
			w.key()
			w.add(":0}")
		}
	}
	w.one(spaces)
}

func document(choices []byte) []byte {
	w := &writer{choices: choices}
	n := max(0, w.pick(8)-4)
	at := make([]int, n)
	for i := range at {
		at[i] = w.pick(256)<<8 + w.pick(256)
	}
	w.value()
	for _, a := range at {
		i := a % (len(w.out) + 1)
		tail := bytes.Clone(w.out[i:])
		w.out = w.out[:i]
		switch w.pick(4) {
		case 0:
			w.one(damage)
		case 1: // Replace.
			w.one(damage)
			tail = tail[min(1, len(tail)):]
		case 2: // Drop.
			tail = tail[min(1+w.pick(8), len(tail)):]
		case 3: // Repeat.
			w.out = append(w.out, tail[:min(1+w.pick(32), len(tail))]...)
		}
		w.out = append(w.out, tail...)
	}
	return w.out
}

// Without -fuzz, both targets check only what is added here.
func seeds(from int64, n int, add func([]byte)) {
	r := rand.New(rand.NewSource(from))
	for range make([]int, n) {
		choices := make([]byte, r.Intn(200))
		r.Read(choices)
		add(choices)
	}
}

func FuzzParse(f *testing.F) {
	f.Add([]byte(`[{"a\n":-1.5e+3,"b":[]},true,false,null,"\ud83d\ude00é"]`))
	f.Add([]byte(`{"a"` + strings.Repeat(" ", 200) + `:1,"a":2}`))
	seeds(1, 1000, func(choices []byte) { f.Add(document(choices)) })
	f.Fuzz(check)
}

func FuzzDocument(f *testing.F) {
	seeds(2, 2000, func(choices []byte) { f.Add(choices) })
	f.Fuzz(func(t *testing.T, choices []byte) { check(t, document(choices)) })
}
