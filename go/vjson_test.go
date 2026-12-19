package vjson

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"math/rand"
	"reflect"
	"strings"
	"testing"
	"unicode/utf8"
)

func reference(src []byte) (any, error) {
	if !json.Valid(src) {
		return nil, errors.New("invalid")
	}
	d := json.NewDecoder(bytes.NewReader(src))
	d.UseNumber()
	var v any
	err := d.Decode(&v)
	return v, err
}

func TestValues(t *testing.T) {
	src := ` {"a":[1,-0.50,1e999,"x\n\u00e9\ud83d\ude00é"],"b":{},"c":[],"d":[null,true,false],"":""} `
	want := map[string]any{
		"a": []any{json.Number("1"), json.Number("-0.50"), json.Number("1e999"), "x\né😀é"},
		"b": map[string]any{}, "c": []any{}, "d": []any{nil, true, false}, "": "",
	}
	got, err := ParseString(src)
	if err != nil || !reflect.DeepEqual(got, want) {
		t.Fatalf("got %#v, %v", got, err)
	}
	for _, scalar := range []string{"null", "0", `"a"`, "true"} {
		got, err := ParseString(scalar)
		want, _ := reference([]byte(scalar))
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Errorf("%s: got %#v, %v", scalar, got, err)
		}
	}
}

func TestErrors(t *testing.T) {
	for _, c := range []struct {
		src string
		at  int
		msg string
	}{
		{"", 0, "unexpected end"}, {"[1,]", 3, "invalid"}, {"[1", 2, "unexpected end"}, {`{"a":1}}`, 7, "invalid"},
		{`"\ud800"`, 7, "invalid"}, {"\"\xff\"", 1, "invalid"}, {"\xef\xbb\xbf{}", 0, "invalid"}, {"01", 1, "invalid"},
		{`{"a":1,"a":2}`, 7, "duplicate"}, {`{"a":1,"\u0061":[]}`, 7, "duplicate"}, {`[{"k":{},"k":{}}]`, 9, "duplicate"},
	} {
		v, err := ParseString(c.src)
		var e *Error
		if v != nil || !errors.As(err, &e) || e.Offset != c.at || !strings.Contains(e.Error(), c.msg) {
			t.Errorf("%q: got %v, %v", c.src, v, err)
		}
	}
}

func randomValue(r *rand.Rand, depth int) any {
	n := 5
	if depth > 0 {
		n = 8
	}
	switch k := r.Intn(n); {
	case k == 0:
		return []any{nil, true, false}[r.Intn(3)]
	case k < 3:
		return r.NormFloat64() * 1e10
	case k < 5:
		s := ""
		for range make([]int, r.Intn(6)) {
			s += []string{"a", `"`, `\`, "/", "\n", "\x00", "é", "€", "😀", "<", "\u2028"}[r.Intn(11)]
		}
		return s
	case k < 7:
		a := []any{}
		for range make([]int, r.Intn(5)) {
			a = append(a, randomValue(r, depth-1))
		}
		return a
	default:
		m := map[string]any{}
		for i := range make([]int, r.Intn(5)) {
			m[fmt.Sprint(i, randomValue(r, 0))] = randomValue(r, depth-1)
		}
		return m
	}
}

// Whatever this package accepts, encoding/json must accept with the same
// value. The converse holds only for documents without the things it lets by:
// malformed UTF-8, unpaired surrogates and duplicate keys.
func TestMatchesStandardLibrary(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	const damage = "[]{}\",:\\0-.eu \xc3"
	accepted := 0
	for i := 0; i < 20000; i++ {
		src, err := json.Marshal(randomValue(r, 4))
		if err != nil {
			t.Fatal(err)
		}
		want, _ := reference(src)
		if got, err := Parse(src); err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%s: got %#v, %v", src, got, err)
		}
		src[r.Intn(len(src))] = damage[r.Intn(len(damage))]
		got, err := Parse(src)
		want, wantErr := reference(src)
		if err == nil {
			accepted++
			if wantErr != nil || !reflect.DeepEqual(got, want) {
				t.Fatalf("%q: got %#v, want %#v, %v", src, got, want, wantErr)
			}
		} else if wantErr == nil && utf8.Valid(src) && !strings.Contains(string(src), `\ud`) && !strings.Contains(err.Error(), "duplicate") {
			t.Fatalf("%q: %v", src, err)
		}
	}
	t.Logf("%d damaged documents were still valid", accepted)
}

func TestNesting(t *testing.T) {
	const depth = MaxDepth
	v, err := ParseString(strings.Repeat("[", depth) + strings.Repeat("]", depth))
	if err != nil {
		t.Fatal(err)
	}
	levels := 0
	for a := v.([]any); len(a) == 1; a = a[0].([]any) {
		levels++
	}
	if levels != depth-1 {
		t.Fatalf("got %d levels", levels)
	}
	if _, err := ParseString(strings.Repeat("[", depth) + strings.Repeat("]", depth-1) + "}"); err == nil {
		t.Fatal("accepted a mismatched bracket")
	}
	// Printing a value this deep would overflow the stack, which nothing can catch.
	for _, open := range []string{"[", `{"a":`} {
		var e *Error
		if _, err := ParseString(strings.Repeat(open, 1_000_000) + "0" + strings.Repeat(map[string]string{"[": "]"}[open]+map[string]string{`{"a":`: "}"}[open], 1_000_000)); !errors.As(err, &e) || e.Offset != MaxDepth*len(open) {
			t.Fatalf("a million levels of %s: %v", open, err)
		}
	}
}

func FuzzParse(f *testing.F) {
	f.Add([]byte(`[{"a\n":-1.5e+3,"b":[]},true,false,null,"\ud83d\ude00é"]`))
	f.Fuzz(func(t *testing.T, src []byte) {
		got, err := Parse(src)
		if err != nil {
			return
		}
		want, wantErr := reference(src)
		if wantErr != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%q: got %#v, want %#v, %v", src, got, want, wantErr)
		}
	})
}

func benchmark(b *testing.B, parse func([]byte) (any, error)) {
	src := []byte("[" + strings.Repeat(`{"id":"txn_8f2kq","amount":-12.50,"pending":false,"category":["food","coffee"],"note":null},`, 1000) + "0]")
	b.SetBytes(int64(len(src)))
	for i := 0; i < b.N; i++ {
		if _, err := parse(src); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkParse(b *testing.B)        { benchmark(b, Parse) }
func BenchmarkEncodingJSON(b *testing.B) { benchmark(b, reference) }
