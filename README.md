<p align="center">
  <img src="docs/octopus.png" width="148" alt="A teal octopus holding a golden cube marked with JSON braces beside a green checkmark">
</p>

<h1 align="center">verified-json</h1>

<p align="center">
  Strict JSON for C, Go, Java, Python and TypeScript. Lean 4 checks the proofs of one parser for six targets.
</p>

With enough tape, the strict parser accepts RFC 8259 in well-formed UTF-8
with two exceptions. It rejects unpaired surrogate escapes such as `"\ud800"`
and objects that repeat a key, such as `{"admin":false,"admin":true}`.
Other parsers can silently resolve these repeats in different ways.
`"a"` and `"\u0061"` count as the same key, but `"a"` and `"A"` do not.
Trailing commas, `NaN`, leading zeros, comments, a byte order mark and
anything after the value are errors too. The language packages also refuse
[numbers they cannot hold](IMPLEMENTATION.md#numbers).

The idea came from [CVE-2026-143945](https://nodejs.org/en/blog/vulnerability/december-2026-json-parse-vulnerability).
V8 built objects while it parsed, and some errors in nested input returned
without undoing that work in order, which corrupted memory. Here the parser
only fills in a flat index of the input, called a tape. It allocates nothing,
does not recurse, and is proven to stay in bounds on malformed input too.
Objects are built from the tape afterwards, so malformed input never reaches
that code.

## Try it

The packages are on PyPI, npm and Maven Central, all called `verified-json`. The Java
and TypeScript packages run on any system. Python has wheels for Linux and macOS on
x86-64 and ARM64, and for Windows on x86-64. Go and C build from source, which needs a C
compiler but not Lean. For other systems, see [Windows](IMPLEMENTATION.md#windows) and
[ARMv7 and i686](IMPLEMENTATION.md#selecting-a-target).

### Python

Run `pip install verified-json` with CPython 3.10 or later.

```python
import verified_json

verified_json.loads('{"name": "seal", "tags": [1, 2.5]}')  # {'name': 'seal', 'tags': [1, 2.5]}
verified_json.loads(b'[1,]')            # verified_json.Error: invalid JSON at byte 3
verified_json.loads('{"a":1,"a":2}')    # verified_json.Error: duplicate object key at byte 7
```

See the [Python API](python/README.md).

<details>
<summary><strong>TypeScript</strong> · Node, browsers and bundlers</summary>

The package runs the parser as WebAssembly, on Node 20 or later. Run
`npm install verified-json`, save this as `seal.mjs` and run `node seal.mjs`.

```js
import { parse } from "verified-json";

console.log(parse('{"name": "seal", "tags": [1, 2.5]}'));
console.log(parse("[12345678901234567890]", { number: BigInt })); // [ 12345678901234567890n ]
```

See the [TypeScript API](typescript/README.md).

</details>

<details>
<summary><strong>Java</strong> · Java 11 and later, without native code</summary>

Add the package to your build:

```xml
<dependency>
  <groupId>me.seancassidy</groupId>
  <artifactId>verified-json</artifactId>
  <version>0.1.0</version>
</dependency>
```

Or, with Gradle, `implementation("me.seancassidy:verified-json:0.1.0")`.

```java
import me.seancassidy.verifiedjson.Json;

class Seal {
  public static void main(String[] args) {
    System.out.println(Json.parse("{\"name\": \"seal\", \"tags\": [1, 2.5]}")); // {name=seal, tags=[1, 2.5]}
  }
}
```

See the [Java API](java/README.md).

</details>

<details>
<summary><strong>Go</strong> · Parse into Go values</summary>

The [Go package](go/verifiedjson.go) uses cgo and Go 1.22+. In your module, run
`go get github.com/cxxr/verified-json/go`, save this as `seal.go` and run `go run seal.go`.

```go
package main

import (
    "fmt"

    verifiedjson "github.com/cxxr/verified-json/go"
)

func main() {
    v, err := verifiedjson.ParseString(`{"name": "seal", "tags": [1, 2.5]}`)
    if err != nil {
        panic(err)
    }
    fmt.Println(v) // map[name:seal tags:[1 2.5]]
}
```

</details>

<details>
<summary><strong>C</strong> · Read the tape directly</summary>

Save this as `seal.c` in the repository root, on AArch64 or x86-64 Linux or macOS. See
the [buffer contract](IMPLEMENTATION.md#buffer-contract).

```c
#include <stdio.h>
#include <string.h>
#include "vjson.h"

int main(void) {
    const char *src = "{\"name\": \"seal\", \"tags\": [1, 2.5]}";
    vjson_entry tape[16];
    int32_t n = vjson_parse(tape, 16, (const uint8_t *)src, strlen(src));
    if (n <= 0) {
        if (n == 0) fprintf(stderr, "the tape is too short\n");
        else fprintf(stderr, "invalid JSON or repeated key at byte %zu\n", vjson_error_offset(n));
        return 1;
    }
    for (int32_t i = 0; i < n; i++)
        printf("%c starts at byte %u\n", src[tape[i].start], tape[i].start);
}
```

```sh
make
arch=$(uname -m | sed 's/arm64/aarch64/')
cc -Iinclude seal.c "build/$arch/libvjson.a" -o seal
./seal
```

C names start with `vjson_`, to keep them short. C callers convert numbers themselves.
If you must accept repeated keys, use `vjson_parse_allow_duplicates` and decide what a
repeat means.

</details>

## Speed

verified-json is a little faster than Python's `json` and about twice as fast as Go's
`encoding/json`. Node's `JSON.parse` is 2.4 to 8 times as fast as verified-json, Java's
Jackson up to 2.7 times, and the fastest C++ parser, simdjson, up to 11 times.
verified-json in turn is 1.9 to 29 times as fast as rattle-json-parser, which answers
the same V8 bug with a proof of memory safety. Of the 32 parsers in [the
comparison](BENCHMARK.md), only verified-json and Go's `encoding/json/v2` refuse
repeated keys, lone surrogates, invalid UTF-8 and `NaN` alike.

## What Lean checks

![One parser written in Lean is proven correct, translated to AArch64, ARMv7, x86-64, i686, WebAssembly and Java with a proof for each, and printed.](docs/verification.svg)

Each proof assumes a valid call, including mapped buffers, independently backed
tape entries, intact tables and the target calling convention. For a stable input
of up to 2,147,483,646 bytes, Lean checks that the modeled strict parser

- accepts exactly the documents in the [specification](lean/VJson/Spec.lean) in
  which no object [repeats a key](lean/VJson/Keys.lean), and returns the tape
  the specification gives them when there is enough tape
- can return zero when space runs out, even on invalid input. One entry per
  input byte suffices, including scratch space for checking keys
- reports syntax errors at the first impossible byte or at end of input.
  Only complete grammatical documents reach duplicate checking, which reports
  the first repeated key in the first object with a repeat, in tape order
- has only one possible answer for each input and tape length, so nothing left
  over in memory can influence it
- only makes memory accesses it is allowed to, on valid and invalid input, and
  leaves all other memory as it was
- finishes within a number of instructions proportional to `n log n` for `n`
  bytes, even if someone chose the keys to be slow to compare
- preserves the protected registers and keeps data accesses away from the
  return address. The actual return instruction is outside the model. In Java this
  means instead that no array index is ever wrong

Separate proofs for changing input guarantee termination and numeric bounds
on counts and offsets. The answer can be meaningless and the call may take
[very long](IMPLEMENTATION.md#steps). Never traverse a tape with changed input.
There are no such proofs for Java, where the package parses a copy of its own.

With stable input, the variant that accepts repeated keys takes linear time
and leaves the tape after its last entry untouched on success. The decoder
for string escapes produces the right text for every accepted string and
stays in bounds on arbitrary bytes.

For accepted input, Lean also checks that tape entries nest properly, object
keys are strings and offsets are in range. These structural properties alone
cannot validate arbitrary input or a caller-supplied tape.

The kernel checks that the emitter produces the checked-in native assembly
sources, Wasm binary and Java class. Correct execution also depends on the
instruction models, printers, binary encoder, toolchain, ABI and runtime. We
[test the models](IMPLEMENTATION.md#checking-the-instruction-models) on about
160,000 machine states across processors, QEMU, Node and the JVM. The C entry
points and the code that builds objects in each language are outside the proofs.
Unlike [verified-base64](https://github.com/cxxr/verified-base64), the running
time depends on the input's contents, so don't use this parser where timing must
not reveal a secret.

Run `make test` for native tests. With Lean installed through `elan`, run
`make check-asm` to check the proofs and compare the generated code with
the checked-in files.

## Credits

Inspired by [verified-garbage](https://github.com/pyca/verified-garbage) by Alex Gaynor
and Paul Kehrer, which writes cryptography as assembly proven correct in Lean.

**[Implementation guide](IMPLEMENTATION.md)** · [Target support](IMPLEMENTATION.md#target-guide) · [Tests](IMPLEMENTATION.md#building-and-testing) · [Benchmarks](BENCHMARK.md) · [MIT license](LICENSE)
