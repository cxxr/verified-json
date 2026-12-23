//go:build !arm || arm.7

// Package verifiedjson parses strict RFC 8259 JSON with a parser verified in Lean.
//
// The proofs cover the instruction models that validate the input and record
// where each value is. This package builds Go values from that record, and
// only after the whole input has been accepted. The wrapper is trusted. The
// input must not change during a call. If someone else can write to it, copy it
// first. The package needs cgo and, on 32-bit Arm, GOARM=7.
//
// The C and assembly files in this directory are copies, because Go compiles
// only what is inside the package. Edit the originals in the repository root,
// then run `make sync-go`.
package verifiedjson

/*
#cgo arm CFLAGS: -march=armv7-a -mfpu=vfpv3-d16
#include "vjson.h"
*/
import "C"

import (
	"bytes"
	"encoding/json"
	"fmt"
	"unsafe"
)

// MaxDepth is how deeply arrays and objects may be nested, as in encoding/json.
// The parser itself needs no limit. But Go cannot recover from a stack
// overflow, so printing or comparing a deeper value could end the program.
const MaxDepth = 10000

// Error describes input that is not strict JSON.
type Error struct {
	Offset int // byte offset into the input
	msg    string
}

func (e *Error) Error() string { return fmt.Sprintf("verifiedjson: %s at byte %d", e.msg, e.Offset) }

// entry matches vjson_entry.
type entry struct{ start, stop uint32 }

// Check byte-size arithmetic before make, including on the full-capacity retry.
// A representable size can still exceed available memory.
func tapeFits(entries int, maxBytes uintptr) bool {
	return uintptr(entries) <= maxBytes/unsafe.Sizeof(entry{})
}

// Parse returns the value of a JSON document: nil, bool, string, json.Number,
// []any or map[string]any. Numbers keep their exact text, so converting one
// can fail, for example when it does not fit a float64. Malformed input,
// duplicate object keys, nesting deeper than MaxDepth and more than
// 2,147,483,646 bytes return an *Error. So does a tape size that would
// overflow the address space.
//
// Parse allocates 2 to 10 bytes per byte of input before it builds any values.
// With them it can need about 80, for example for many tiny objects, as
// encoding/json does. Go cannot recover from running out of memory, so limit the
// length of input that you don't trust.
//
// Keys that differ in case or Unicode normalization are different keys. When
// encoding/json fills a struct it ignores case, so {"admin":false,"Admin":true}
// passes here and sets a field named Admin to true there. Check the struct that
// you will use, not a map that was parsed separately.
func Parse(src []byte) (any, error) {
	if uint64(len(src)) > C.VJSON_MAX_INPUT {
		return nil, &Error{0, "input is too large"}
	}
	// Most documents need far fewer entries than bytes.
	capacity := len(src)/4 + 64
	if !tapeFits(capacity, ^uintptr(0)) {
		return nil, &Error{0, "input is too large"}
	}
	tape := make([]entry, capacity)
	n := run(tape, src, false)
	if n == 0 {
		if !tapeFits(len(src), ^uintptr(0)) {
			return nil, &Error{0, "input is too large"}
		}
		tape = make([]entry, len(src))
		n = run(tape, src, false)
	}
	if n <= 0 {
		at := int(-(int64(n) + 1))
		switch {
		case at == len(src):
			return nil, &Error{at, "unexpected end of JSON"}
		case src[at] == '"' && run(tape, src, true) > 0:
			return nil, &Error{at, "duplicate object key"}
		}
		return nil, &Error{at, "invalid JSON"}
	}
	return build(src, tape[:n])
}

// ParseString is Parse for a string.
func ParseString(src string) (any, error) {
	return Parse(unsafe.Slice(unsafe.StringData(src), len(src)))
}

// Impl names the implementation in use, such as "aarch64".
func Impl() string { return C.GoString(C.vjson_impl()) }

func run(tape []entry, src []byte, allowDuplicates bool) int32 {
	t, room := (*C.vjson_entry)(unsafe.Pointer(unsafe.SliceData(tape))), C.size_t(len(tape))
	s, n := (*C.uint8_t)(unsafe.Pointer(unsafe.SliceData(src))), C.size_t(len(src))
	if allowDuplicates {
		return int32(C.vjson_parse_allow_duplicates(t, room, s, n))
	}
	return int32(C.vjson_parse(t, room, s, n))
}

// text decodes the string at e.
func text(src []byte, e entry) string {
	s := src[e.start+1 : e.stop-1]
	if bytes.IndexByte(s, '\\') < 0 {
		return string(s)
	}
	dst := make([]byte, len(s))
	n := C.vjson_unescape((*C.uint8_t)(unsafe.Pointer(unsafe.SliceData(dst))),
		(*C.uint8_t)(unsafe.Pointer(unsafe.SliceData(s))), C.size_t(len(s)))
	return string(dst[:n])
}

// open is an array or object whose contents are being built.
type open struct {
	array  []any
	object map[string]any // nil for an array
	end    int            // tape index just past the contents
	key    string
	hasKey bool
}

// build walks the tape once. Nesting lives in a slice, not on the call stack.
// The parser has already rejected objects that repeat a key.
func build(src []byte, tape []entry) (any, error) {
	stack := make([]open, 0, 16)
	// A finished array is stored into its parent when it closes, because
	// append may move it while it grows.
	var last any
	finish := func(v any) {
		if len(stack) == 0 {
			last = v
			return
		}
		top := &stack[len(stack)-1]
		if top.object == nil {
			top.array = append(top.array, v)
			return
		}
		top.object[top.key] = v
		top.hasKey = false
	}
	for i := 0; ; i++ {
		for len(stack) > 0 && stack[len(stack)-1].end == i {
			done := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			var v any = done.array
			if done.object != nil {
				v = done.object
			}
			finish(v)
		}
		if i == len(tape) {
			return last, nil
		}
		e := tape[i]
		if len(stack) > 0 {
			if top := &stack[len(stack)-1]; top.object != nil && !top.hasKey {
				top.key, top.hasKey = text(src, e), true
				continue
			}
		}
		kind := src[e.start]
		if (kind == '{' || kind == '[') && len(stack) == MaxDepth {
			return nil, &Error{int(e.start), "nested too deeply"}
		}
		var v any
		switch kind {
		case '{':
			stack = append(stack, open{object: map[string]any{}, end: int(e.stop)})
			continue
		case '[':
			stack = append(stack, open{array: []any{}, end: int(e.stop)})
			continue
		case '"':
			v = text(src, e)
		case 't':
			v = true
		case 'f':
			v = false
		case 'n':
			v = nil
		default:
			v = json.Number(src[e.start:e.stop])
		}
		finish(v)
	}
}
