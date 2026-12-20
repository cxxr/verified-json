<p align="center">
  <img src="docs/octopus.png" width="148" alt="A teal octopus holding a golden cube marked with JSON braces beside a green checkmark">
</p>

<h1 align="center">verified-json</h1>

<p align="center">
  Strict JSON for C, Go, Python and TypeScript. The parser's machine code has proofs checked by Lean 4.
</p>

Every input is either a valid JSON document or an error, on every path. The
parser accepts RFC 8259 in well-formed UTF-8, with two exceptions: it rejects
half of a surrogate pair, such as `"\ud800"`, and objects that repeat a key, such
as `{"admin":false,"admin":true}`, which other parsers silently resolve in
different ways. `"a"` and `"\u0061"` count as the same key, but `"a"` and `"A"`
do not. Trailing commas, `NaN`, leading zeros, comments, a byte order mark and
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

Run the examples from the repository root on AArch64 or x86-64 Linux or macOS.
The generated code ships with the source, so you can build without Lean.
The TypeScript package runs in Node and browsers on any system. For other systems, see
[Windows](IMPLEMENTATION.md#windows) and
[ARMv7 and i686](IMPLEMENTATION.md#selecting-a-target).

### Python

In a CPython 3.10+ virtual environment, run `python3 -m pip install .`.

```python
import vjson

vjson.loads('{"name": "seal", "tags": [1, 2.5]}')  # {'name': 'seal', 'tags': [1, 2.5]}
vjson.loads(b'[1,]')        # vjson.Error: invalid JSON at byte 3
vjson.loads('{"a":1,"a":2}')  # vjson.Error: duplicate object key at byte 7
```

See the [Python API](python/README.md).

<details>
<summary><strong>TypeScript</strong> · Node, browsers and bundlers</summary>

The package runs the parser as WebAssembly. Save this as `seal.ts` and run it
with `node seal.ts` on Node 22.18 or later.

```ts
import { parse } from "./typescript/src/index.ts";

console.log(parse('{"name": "seal", "tags": [1, 2.5]}'));
console.log(parse("[12345678901234567890]", { number: BigInt })); // [ 12345678901234567890n ]
```

See the [TypeScript API](typescript/README.md).

</details>

<details>
<summary><strong>Go</strong> · Parse into Go values</summary>

Save this as `seal.go`. The [Go package](go/vjson.go) uses cgo and Go 1.22+.

```go
package main

import (
    "fmt"

    vjson "github.com/plaid/verified-json/go"
)

func main() {
    v, err := vjson.ParseString(`{"name": "seal", "tags": [1, 2.5]}`)
    if err != nil {
        panic(err)
    }
    fmt.Println(v) // map[name:seal tags:[1 2.5]]
}
```

```sh
(cd go && go run ../seal.go)
```

</details>

<details>
<summary><strong>C</strong> · Read the tape directly</summary>

Save this as `seal.c`. See the [buffer contract](IMPLEMENTATION.md#buffer-contract).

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

C callers convert numbers themselves. If you must accept repeated keys, use
`vjson_parse_allow_duplicates` and decide what a repeat means.

</details>

## What Lean checks

![One parser written in Lean is proven correct, translated to AArch64, ARMv7, x86-64, i686 and WebAssembly with a proof for each, and printed.](docs/verification.svg)

For every input just under 2 GiB or shorter, on each of the five targets, Lean
checks that the parser

- accepts exactly the documents in the [specification](lean/VJson/Spec.lean) in
  which no object [repeats a key](lean/VJson/Keys.lean), and returns the tape
  the specification gives them, or reports that the caller's tape is too short
- rejects everything else, and says where: the first byte that no document could
  have there, or the first repeated key in the first object that has one
- has only one possible answer for each input and tape length, so nothing left
  over in memory can influence it
- only makes memory accesses it is allowed to, on valid and invalid input, and
  leaves all other memory as it was
- finishes within a number of instructions proportional to `n log n` for `n`
  bytes, even if someone chose the keys to be slow to compare
- stays in bounds and finishes even if something else changes the input while it
  runs, as can happen with shared memory, though its answer then means nothing
  and may take [very long](IMPLEMENTATION.md#steps)
- never reads or writes the stack pointer, return address or other reserved
  registers, except for a stack frame on i686, and returns with every register
  the calling convention protects unchanged

The variant that accepts repeated keys takes linear time and leaves the tape
after its last entry as it was. The decoder for string escapes has matching
guarantees. Its text is right for every string the parser accepts, and it stays
in bounds on anything else.

Lean also checks what the language packages rely on: that a tape's entries
nest properly, that object keys are strings, and that every offset is in range.

The proofs stop at the instruction model. That model is [compared with the
real thing](IMPLEMENTATION.md#checking-the-instruction-models) on 130,000 random
machine states: with processors for AArch64 and x86-64, QEMU for ARMv7 and i686,
and Node for WebAssembly. The printers, toolchain, C entry points and the code
that builds objects in each language are tested, not proven. Unlike
[verified-base64](https://github.com/plaid/verified-base64),
the running time depends on the input's contents, so don't use this parser
where timing must not reveal a secret.

Run `make test` for native tests. With Lean installed through `elan`, run
`make check-asm` to check the proofs and compare the generated code with
the checked-in files.

**[Implementation guide](IMPLEMENTATION.md)** · [Target support](IMPLEMENTATION.md#target-guide) · [Tests](IMPLEMENTATION.md#building-and-testing) · [Benchmarks](IMPLEMENTATION.md#performance) · [MIT license](LICENSE)
