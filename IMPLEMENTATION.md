# Implementation guide

[Quick start](README.md) · [Source map](#source-map) · [The tape](#the-tape) · [Buffer contract](#buffer-contract) · [Proofs](#reading-the-proofs) · [Targets](#target-guide) · [Trust boundary](#trust-boundary) · [Tests](#building-and-testing) · [Performance](#performance)

**Edit the programs in Lean.** [Core/Code.lean](lean/VJson/Core/Code.lean)
holds the parser and the string decoder, written once for a small portable
instruction set. Each target translates that set one instruction at a time.
[Emit.lean](lean/Emit.lean) passes the translated programs to the printers,
which produce the files in [asm/](asm/).

This differs from [verified-base64](https://github.com/plaid/verified-base64),
where every target has its own hand-written routines and proofs. JSON needs far
more logic and gains less from vector instructions, so it is proven once.

The native build and Python packaging consume the checked-in assembly
directly. Go compiles only what is inside its package, so [go/](go/) holds
copies of the header, entry points and assembly. The TypeScript package holds
the WebAssembly module as a [base64 string](typescript/src/wasm.ts). `make asm`
refreshes both, and `make check-go` and `make check-ts` compare them. If you
edit a program and run only `make test`, you may still be testing the old code.

## Source map

| Change | Start here | Check alongside it |
| --- | --- | --- |
| What counts as JSON, or the tape's meaning | [Spec.lean](lean/VJson/Spec.lean) | [Automaton.lean](lean/VJson/Automaton.lean), [Lexical.lean](lean/VJson/Lexical.lean), [Complete.lean](lean/VJson/Complete.lean), [Sound.lean](lean/VJson/Sound.lean) |
| What callers are promised | [Contract.lean](lean/VJson/Contract.lean) | [Refine.lean](lean/VJson/Refine.lean), the header comments |
| Parser or decoder instructions, lookup tables | [Core/Code.lean](lean/VJson/Core/Code.lean) | [ParseProof.lean](lean/VJson/Core/ParseProof.lean), [UnescapeProof.lean](lean/VJson/Core/UnescapeProof.lean), [TableProof.lean](lean/VJson/Core/TableProof.lean) |
| New portable instruction | [Core/Isa.lean](lean/VJson/Core/Isa.lean) | `lower` and `sound` in every target |
| How a target spells or executes an instruction | Target `Isa.lean` in the [target guide](#target-guide) | `step`, `ok`, `encodable`, printer |
| Execution or permission semantics | [Machine.lean](lean/VJson/Machine.lean), [Mem.lean](lean/VJson/Mem.lean) | [Lower.lean](lean/VJson/Lower.lean), [Regression.lean](lean/VJson/Regression.lean) |
| C API | [vjson.h](include/vjson.h), [dispatch.c](src/dispatch.c) | `make sync-go`, all bindings |
| Language binding | [Go](go/vjson.go), [CPython](python/vjson/_vjson.c), [TypeScript](typescript/src/index.ts) | That package's tests |

### Changing a program

1. Edit [Core/Code.lean](lean/VJson/Core/Code.lean) and repair its proof. The
   target proofs only need attention if you add an instruction. If you use a
   larger immediate, the `encodable_all` theorems report targets that cannot
   hold it.
2. Add a failing case to [Regression.lean](lean/VJson/Regression.lean) for a
   proof gap or to the runtime suite for a behavior change. Import new proof
   modules in [VJson.lean](lean/VJson.lean) so the default build checks them.
3. Run `make asm` to rebuild the proofs, regenerate every output and copy them
   into `go/` and `typescript/`. Review `git diff -- asm/` and include the
   generated changes with the Lean edits. Run `make check-asm`, then the
   [tests for each target](#building-and-testing).

## The tape

The parser reads one byte at a time. One table lookup gives the byte's class
and a second gives the action for that class in the current state. Most actions
only change the state. The rest open, finish or close a tape entry.

Every value and object key gets one entry, in document order.

| Entry | `start` | `stop` |
| --- | --- | --- |
| String, number, `true`, `false`, `null` | Byte offset of its first byte | Byte offset just past its last |
| Array, object | Byte offset of its bracket | Tape index just past its last descendant |

`{"a": [1, 2]}` has the tape `(0,5) (1,4) (6,5) (7,8) (10,11)`. The byte at
`start` tells what kind of value it is.

**There is no parser stack.** While an array or object is open, its `stop`
field holds a link to the container around it. Closing it reads that link back
and then writes the real `stop`. The depth of nesting is limited only by the
length of the tape. [Invariant.lean](lean/VJson/Invariant.lean) proves that
these links are intact after every step on every input, so an error can happen
at any point without leaving anything to unwind.

## Buffer contract

The [C API](include/vjson.h) takes lengths in bytes and tape capacity in
entries. Keep the source stable and readable and the destination writable for
its full size. The ranges must be disjoint and must not wrap past the end of
the address space.

| Operation on `n` input bytes | Space to reserve | Return value |
| --- | --- | --- |
| `vjson_parse(tape, capacity, src, n)` | `capacity` entries of 8 bytes | Entries written if positive, `0` if the tape is too short, `-(offset + 1)` if malformed |
| `vjson_unescape(dst, src, n)` | `n` bytes | Bytes written |

**Parse.** A capacity of `n` entries always suffices, and then the result is
never `0`. Real documents usually need fewer than `n / 4`. The bindings try
`n / 4 + 16` first and `n` if that fails. `vjson_error_offset` gives the
offset of the first byte that no valid document could have there, or `n` if the
input ended too early. Tests cover that exact position. The proofs only
show that it lies within the input. Both functions return `VJSON_TOO_LARGE` for
more than `VJSON_MAX_INPUT` (2,147,483,646) bytes, without reading them.

**Unescape.** Pass the inside of a string from the tape, from `start + 1` up to
`stop - 1`. Without a backslash the result is a copy, so callers can skip it.

### Bindings

Each binding makes one pass over the finished tape with an explicit stack on
the heap. Deep nesting cannot exhaust the call stack.

- **[Go](go/vjson.go)** returns `nil`, `bool`, `string`, `json.Number`,
  `[]any` and `map[string]any`. Numbers keep their exact text.
- **[Python](python/README.md)** returns the types the `json` module does.
  Mutable inputs are copied, because validating and building both read them.
- **[TypeScript](typescript/README.md)** returns the values `JSON.parse` does.
  It copies the input and the tape out of WebAssembly memory before building,
  so a number callback can call `parse` again. Strings are slices of the
  input, so a long string that you keep can keep the whole document in memory.
  An instance that grew past 64 MiB is dropped, because WebAssembly memory
  cannot shrink.

All three reject duplicate keys after decoding escapes, so `"a"` and `"\u0061"`
are the same key. Python and TypeScript also reject numbers that round to
infinity.

## Reading the proofs

Read them from the outside in.

1. **The promise.** `parse_correct` and `unescape_correct` in each target's
   `Proof.lean` say what holds for any call that respects the layout.
   [Contract.lean](lean/VJson/Contract.lean) defines `ParseOK` and `UnescapeOK`.
2. **The meaning.** [Spec.lean](lean/VJson/Spec.lean) defines JSON as grammar
   rules close to those of RFC 8259. Each rule also gives the tape of what it
   describes. `Document src t` says that `src` is a document with tape `t`.
3. **The mathematics.** [Automaton.lean](lean/VJson/Automaton.lean) is the
   parser as a function on lists. `sound` proves that what it accepts is a
   document. `complete_run` proves that it accepts every document whose tape
   fits. `Document.unique` follows: a document has exactly one tape.
4. **The program.** `parse_runs` in
   [ParseProof.lean](lean/VJson/Core/ParseProof.lean) proves that each turn of
   the portable loop is one step of the automaton, in bounds. `unescape_runs`
   does the same for the string decoder.
5. **The targets.** [Lower.lean](lean/VJson/Lower.lean) proves once that
   translating every instruction correctly translates every program correctly.
   Each target's `sound` supplies that for its instructions.

`M.Exec ok p s u c` in [Machine.lean](lean/VJson/Machine.lean) says that program
`p` goes from state `s` to `u` in `c` steps, with permission `ok` checked
**before** every instruction. An instruction without permission has no
execution at all, so proving that an execution exists proves that every access
was allowed. The regression `probe_rejected` adds a load one byte past the
input whose result is ignored, and shows that the program then has none.

### Steps

A step is one modeled instruction or branch.

| Target | Parser, at most | String decoder, at most |
| --- | --- | --- |
| x86-64 | 46n + 75 | 99n + 20 |
| WebAssembly | 46n + 60 | 99n + 5 |
| AArch64 | 92n + 118 | 198n + 8 |
| ARMv7 | 92n + 126 | 198n + 16 |
| i686 | 230n + 309 | 495n + 34 |

These are proof bounds, not measurements. They show that no input takes
more than linear time.

## Target guide

All native targets require little-endian byte order. Each has one
implementation, so there is no CPU detection. `vjson_impl()`, `vjson.Impl()` in
Go and `vjson.impl()` in Python return its name.

| Target | Symbols after `vjson_parse_` or `vjson_unescape_` | Lean namespace |
| --- | --- | --- |
| [AArch64](lean/VJson/Arm/Code.lean) | `aarch64` | `VJson.Arm` |
| [ARMv7-A](lean/VJson/Arm32/Code.lean) | `armv7` | `VJson.Arm32` |
| [x86-64](lean/VJson/X86/Code.lean) | `x86_64` | `VJson.X86` |
| [i686](lean/VJson/X86_32/Code.lean) | `i686` | `VJson.X86_32` |
| [WebAssembly](lean/VJson/Wasm/Code.lean) | exports `parse` and `unescape` | `VJson.Wasm` |

- **AArch64.** Uses only x0–x13, all caller-saved, and no stack.
- **ARMv7-A.** A32 code for hard-float systems with VFP. It borrows r4–r11 and
  keeps the caller's values in d0–d3, so it needs no stack.
- **x86-64.** System V arguments. It borrows rbx, rbp and r12 and keeps the
  caller's values in xmm0–xmm2, so it never writes to the stack. The theorem
  also covers the return address.
- **i686.** Integer instructions only. Most portable registers live in a
  44-byte stack frame. The output must be disjoint from the 48 bytes below the
  stack pointer at entry, the return address and the arguments.
- **WebAssembly.** The emitter writes the binary module directly.
  [vjson.wat](asm/vjson.wat) is the same module as text, and `make check-wat`
  checks that another assembler turns it into the same bytes. The tables occupy
  the first 3,648 bytes of memory.

## Trust boundary

| Layer | What a reviewer must check |
| --- | --- |
| Specification | [Spec.lean](lean/VJson/Spec.lean) and [Contract.lean](lean/VJson/Contract.lean) say what you want from a JSON parser. |
| Machine model | `Exec` in [Machine.lean](lean/VJson/Machine.lean), memory and permissions in [Mem.lean](lean/VJson/Mem.lean), and `step`, `test` and `ok` in each `Isa.lean` match the hardware or the WebAssembly standard. |
| Translation | [Print.lean](lean/VJson/Print.lean), the printer in each `Isa.lean`, the WebAssembly encoder, the assembler and the linker preserve instruction meaning, labels and tables. `make check-asm` checks source equality only. |
| Environment | The caller provides the mapped buffers, stack and return address that `Call` describes. In a browser or Node, the WebAssembly engine is trusted too. |
| Bindings | [dispatch.c](src/dispatch.c) and the code that turns a tape into objects. A bug there can still corrupt memory in C or return wrong values. It only ever sees accepted documents. |

Every theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
[Regression.lean](lean/VJson/Regression.lean) fails the build if that changes. It
also checks the specification on concrete inputs, and that the theorems'
assumptions can be met. For kernel replay of all modules, run
`lake env leanchecker VJson` from `lean/`.

## Building and testing

Run `make` targets from the repository root. Native builds need a C compiler,
an assembler and `ar`. The proof build uses `elan` and the
[repository's pinned Lean version](lean/lean-toolchain).

| Command | Purpose |
| --- | --- |
| `make` | Build `build/<arch>/libvjson.a` from the checked-in assembly and C entry points. |
| `make shared` | Build `libvjson.dylib` on macOS or `libvjson.so` on Linux in the same directory. |
| `make proofs` | Run `lake build` under `lean/`, including the regressions. |
| `make check-asm` | Build the proofs, emit to a separate directory and compare all outputs. |
| `make asm` | Regenerate the checked-in code after editing Lean, then run `make sync-go sync-ts`. |
| `make sync-go`, `make sync-ts` | Refresh the copies in `go/` and `typescript/`. |
| `make check-go`, `make check-ts` | Fail if those copies differ from the originals. |
| `make check-wat` | Assemble `vjson.wat` with `wat2wasm` and compare it with `vjson.wasm`. |
| `make test` | Run native differential tests, guard pages and assembly checks. |
| `make test-asan` | Run a shorter pass with the C code under AddressSanitizer and UBSan. |
| `make go-test` | Run `make check-go`, then the Go tests with cgo for the selected architecture. |
| `make py-test` | Build the CPython extension in place and run the tests. Set `PYTHON` to choose an interpreter. |
| `make ts-test` | Run `make check-ts`, then the TypeScript tests. Needs Node 22.18 or later and nothing from npm. |
| `make bench` | Measure native throughput. |

`npm run build` in `typescript/` compiles the package and needs the TypeScript
compiler. `npm run bench` there compares with `JSON.parse`.

### Selecting a target

Use `ARCH=aarch64`, `x86_64`, `armv7` or `i686`. On Linux, building for another
architecture uses its cross compiler, for example `arm-linux-gnueabihf-gcc`, and
runs the tests under QEMU with the matching sysroot. Override `RUN` to supply
another runner. The same selection works with `make go-test`.

```sh
make test ARCH=armv7
make go-test ARCH=i686
```

[The CI workflow](.github/workflows/ci.yml) checks the proofs and generated
code, tests Linux and macOS on both 64-bit architectures, runs the 32-bit
targets under QEMU, and tests the TypeScript package on Linux and Windows.

### Test coverage

- [The C suite](tests/test.c) compares with [a separate recursive-descent
  parser](tests/ref.h) on result, error offset and tape. It covers every byte
  value at every position of five documents, every two-byte UTF-8 prefix,
  every `\u` escape, 100,000 random and damaged documents, and nesting a
  million levels deep, both intact and broken. Each runs with several tape
  sizes. Buffers sit against inaccessible pages, and the source is read-only.
- [Go tests](go/vjson_test.go) compare with `encoding/json`, and include a fuzz
  target. [Python tests](python/tests/test_vjson.py) compare with `json`, and
  cover leaks and callbacks that change the input.
  [TypeScript tests](typescript/test/vjson.test.ts) compare with `JSON.parse`, and
  cover prototype pollution and callbacks that parse again.

## Performance

Measured on an Apple M5 Pro. This version is plain scalar code. The C column
is the [reference parser](tests/ref.h) from the tests, compiled with `-O2`.

| Document, about 4 KiB | vjson, GB/s | C reference, GB/s |
| --- | ---: | ---: |
| Records | 1.19 | 1.31 |
| Numbers | 1.29 | 1.06 |
| English prose | 0.76 | 1.92 |
| Multilingual text | 1.13 | 2.39 |

Long strings are the weak spot, because every byte waits for the lookup
before it. The best next step is a portable instruction that skips ordinary
string bytes, translated to vector code on each target. Only that instruction's
translation would need new target proofs.

The packages also build objects. These runs parse about 100 KB of records.

| Package | vjson, MB/s | Built-in, MB/s |
| --- | ---: | ---: |
| Go, `encoding/json` 1.27 | 266 | 105 |
| Python 3.15, `json` | 282 | 316 |
| TypeScript on Node 26, `JSON.parse` | 284 | 670 |

On prose, Python reached 616 MB/s against 1,602 for `json`, and TypeScript 598
against 2,913 for `JSON.parse`. On short multilingual and escape-heavy
documents, TypeScript was 8 to 9 times slower than `JSON.parse`.
