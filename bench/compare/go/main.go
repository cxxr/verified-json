// bench PARSER time|probe FILE...
package main

import (
	"encoding/json"
	jsonv2 "encoding/json/v2"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"runtime/debug"
	"slices"
	"time"

	"github.com/bytedance/sonic"
	verifiedjson "github.com/cxxr/verified-json/go"
	goccy "github.com/goccy/go-json"
	jsoniter "github.com/json-iterator/go"
)

var kept any

// into makes a parser of a function that fills in a variable.
func into(unmarshal func([]byte, any) error) func([]byte) (any, error) {
	return func(src []byte) (v any, err error) {
		err = unmarshal(src, &v)
		return v, err
	}
}

// measure returns the median time of one call in nanoseconds, over batches of at least 20 ms.
func measure(parse func([]byte) (any, error), src []byte) float64 {
	batch := func(calls int) float64 {
		start := time.Now()
		for range calls {
			kept, _ = parse(src)
		}
		return float64(time.Since(start)) / float64(calls)
	}
	once := 0.0
	for start := time.Now(); time.Since(start) < 300*time.Millisecond; {
		once = batch(1)
	}
	calls := int(20e6/min(once, batch(1), batch(1))) + 1
	times := make([]float64, 25)
	for i := range times {
		times[i] = batch(calls)
	}
	slices.Sort(times)
	return times[12]
}

func version(module string) string {
	info, _ := debug.ReadBuildInfo()
	for _, dep := range info.Deps {
		if dep.Path == "github.com/"+module {
			return dep.Version
		}
	}
	return runtime.Version()
}

func main() {
	name, mode := os.Args[1], os.Args[2]
	parse := map[string]func([]byte) (any, error){
		"encoding/json":    into(json.Unmarshal),
		"encoding/json/v2": into(func(src []byte, v any) error { return jsonv2.Unmarshal(src, v) }),
		"verified-json":    verifiedjson.Parse,
		"goccy/go-json":    into(goccy.Unmarshal),
		"bytedance/sonic":  into(sonic.Unmarshal),
		"json-iterator/go": into(jsoniter.ConfigCompatibleWithStandardLibrary.Unmarshal),
	}[name]
	release := version(name)
	if name == "verified-json" {
		release = ""
	}
	for _, file := range os.Args[3:] {
		src, err := os.ReadFile(file)
		if err != nil {
			panic(err)
		}
		_, err = parse(src)
		result := "accepts"
		if err != nil {
			result = "rejects"
		}
		if mode == "time" {
			if err != nil {
				panic(err)
			}
			result = fmt.Sprint(measure(parse, src))
		}
		fmt.Println("go\t" + name + "\t" + release + "\t" + filepath.Base(file) + "\t" + fmt.Sprint(len(src)) + "\t" + result)
	}
}
