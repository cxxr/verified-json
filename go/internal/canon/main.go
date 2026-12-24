// Command canon prints what this package makes of each document on standard
// input, in the form python/tests/compare.py describes.
package main

import (
	"bufio"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"sort"
	"strings"

	verifiedjson "github.com/cxxr/verified-json/go"
)

func canon(v any, err error) string {
	var out strings.Builder
	if e, ok := err.(*verifiedjson.Error); ok {
		fmt.Fprintf(&out, "!%d %v", e.Offset, e)
	} else {
		write(&out, v)
	}
	return out.String()
}

func write(out *strings.Builder, v any) {
	switch v := v.(type) {
	case nil:
		out.WriteString("n")
	case bool:
		out.WriteString(map[bool]string{true: "t", false: "f"}[v])
	case json.Number:
		out.WriteString("#" + v.String())
	case string:
		out.WriteString(`"` + hex.EncodeToString([]byte(v)))
	case []any:
		out.WriteString("[")
		for _, item := range v {
			write(out, item)
			out.WriteString(",")
		}
		out.WriteString("]")
	case map[string]any:
		keys := make([]string, 0, len(v))
		for k := range v {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		out.WriteString("{")
		for _, k := range keys {
			out.WriteString(hex.EncodeToString([]byte(k)) + ":")
			write(out, v[k])
			out.WriteString(",")
		}
		out.WriteString("}")
	default:
		panic(fmt.Sprintf("unexpected %T", v))
	}
}

func main() {
	in := bufio.NewReader(os.Stdin)
	for {
		var size uint32
		if err := binary.Read(in, binary.LittleEndian, &size); err == io.EOF {
			return
		} else if err != nil {
			panic(err)
		}
		src := make([]byte, size)
		if _, err := io.ReadFull(in, src); err != nil {
			panic(err)
		}
		fmt.Printf("%s\t%s\t-\t-\n", canon(verifiedjson.Parse(src)), canon(verifiedjson.ParseString(string(src))))
	}
}
