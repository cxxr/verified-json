# Implementation guide

[Quick start](README.md) · [Source map](#source-map) · [The tape](#the-tape) · [Buffer contract](#buffer-contract) · [Proofs](#reading-the-proofs) · [Targets](#target-guide) · [Trust boundary](#trust-boundary) · [Tests](#building-and-testing) · [Performance](#performance)

**Edit the programs in Lean.** [Core/Code.lean](lean/VJson/Core/Code.lean) holds
the parser and the string decoder, and
[Core/StrictCode.lean](lean/VJson/Core/StrictCode.lean) the check for repeated
keys, written once for a small portable instruction set. Each target translates
that set one instruction at a time. [Emit.lean](lean/Emit.lean) passes the
translated programs to the printers, which produce the files in [asm/](asm/).

This differs from [verified-base64](https://github.com/cxxr/verified-base64),
where every target has its own hand-written routines and proofs. JSON needs far
more logic, so that is proven once. Vectors only help with one thing, skipping
plain text, so they are a single portable instruction, `plain`. Three targets
translate it in their own way and prove that.

The native build and Python packaging consume the checked-in assembly
directly. Go compiles only what is inside its package, so [go/](go/) holds
copies of the header, entry points and assembly. The TypeScript package holds
the WebAssembly module as a [base64 string](typescript/src/wasm.ts), and
[java/](java/) a copy of the generated class. `make asm` refreshes them all, and
`make check-go check-ts check-java` compares them. If you edit a program and run
only `make test`, you may still be testing the old code.

## Source map

| Change | Start here | Check alongside it |
| --- | --- | --- |
| What counts as JSON, or the tape's meaning | [Spec.lean](lean/VJson/Spec.lean) | [Automaton.lean](lean/VJson/Automaton.lean), [Lexical.lean](lean/VJson/Lexical.lean), [Complete.lean](lean/VJson/Complete.lean), [Sound.lean](lean/VJson/Sound.lean) |
| What a repeated key is | [Keys.lean](lean/VJson/Keys.lean) | [Dup.lean](lean/VJson/Dup.lean), [KeyFacts.lean](lean/VJson/KeyFacts.lean), [Strict.lean](lean/VJson/Strict.lean), [Plain.lean](lean/VJson/Plain.lean) |
| What callers are promised | [Contract.lean](lean/VJson/Contract.lean), [Tape.lean](lean/VJson/Tape.lean) | [Viable.lean](lean/VJson/Viable.lean), [Outcome.lean](lean/VJson/Outcome.lean), [Strict.lean](lean/VJson/Strict.lean), [Refine.lean](lean/VJson/Refine.lean), the header comments |
| Parser or decoder instructions, lookup tables | [Core/Code.lean](lean/VJson/Core/Code.lean) | [ParseProof.lean](lean/VJson/Core/ParseProof.lean), [UnescapeProof.lean](lean/VJson/Core/UnescapeProof.lean), [TableProof.lean](lean/VJson/Core/TableProof.lean), [Lanes.lean](lean/VJson/Lanes.lean) |
| The check for repeated keys | [Core/StrictCode.lean](lean/VJson/Core/StrictCode.lean) | [StrictText.lean](lean/VJson/Core/StrictText.lean), [StrictSort.lean](lean/VJson/Core/StrictSort.lean), [StrictProof.lean](lean/VJson/Core/StrictProof.lean) |
| New portable instruction | [Core/Isa.lean](lean/VJson/Core/Isa.lean) | `lower` and `sound` in every target |
| How a target spells or executes an instruction | Target `Isa.lean` in the [target guide](#target-guide) | `step`, `ok`, `confined`, `encodable`, printer, [the model tests](#checking-the-instruction-models) |
| Execution or permission semantics | [Machine.lean](lean/VJson/Machine.lean), [Mem.lean](lean/VJson/Mem.lean) | [Lower.lean](lean/VJson/Lower.lean), [Regression.lean](lean/VJson/Regression.lean), [Satisfiable.lean](lean/VJson/Satisfiable.lean) |
| C API | [vjson.h](include/vjson.h), [dispatch.c](src/dispatch.c) | `make sync-go`, all bindings |
| Language binding | [Go](go/verifiedjson.go), [CPython](python/verified_json/_verified_json.c), [TypeScript](typescript/src/index.ts), [Java](java/src/main/java/me/seancassidy/verifiedjson/Json.java) | That package's tests |

### Changing a program

1. Edit the program under [Core/](lean/VJson/Core) and repair its proof. The
   target proofs only need attention if you add an instruction. If you use a
   larger immediate, the `encodable_all` theorems report targets that cannot
   hold it.
2. Add a failing case to [Regression.lean](lean/VJson/Regression.lean) for a
   proof gap or to the runtime suite for a behavior change. Import new proof
   modules in [VJson.lean](lean/VJson.lean) so the default build checks them.
3. Run `make asm` to rebuild the proofs, regenerate every output and copy them
   into `go/`, `typescript/` and `java/`. Review `git diff -- asm/` and include the
   generated changes with the Lean edits. Run `make check-asm`, then the
   [tests for each target](#building-and-testing).

## The tape

The parser reads one byte at a time. One table lookup gives the byte's class
and a second gives the action for that class in the current state. Most actions
only change the state. The rest open, finish or close a tape entry.

**Long strings go faster.** After an ordinary character inside a string, the
parser looks at the next 16 bytes at once and moves past those that are ordinary
too. That stops at a quote, a backslash, a control character or anything that
is not ASCII, and those go through the tables as always. If fewer than 16 bytes
are left, it doesn't look, so it never reads past the end. ARMv7 and i686 have
no vector instructions that every processor supports, and Java has none in its
standard library. There the parser takes each byte by itself.

Every value and object key gets one entry, in document order.

| Entry | `start` | `stop` |
| --- | --- | --- |
| String, number, `true`, `false`, `null` | Byte offset of its first byte | Byte offset just past its last |
| Array, object | Byte offset of its bracket | Tape index just past its last descendant |

`{"a": [1, 2]}` has the tape `(0,5) (1,4) (6,5) (7,8) (10,11)`. The byte at
`start` tells what kind of value it is. In an object, each key is followed by its
value and everything inside that value, and then comes the next key.

**There is no parser stack.** While an array or object is open, its `stop`
field holds a link to the container around it. Closing it reads that link back
and then writes the real `stop`. The depth of nesting is limited only by the
length of the tape. [Invariant.lean](lean/VJson/Invariant.lean) proves that
these links are intact after every step on every input, so an error can happen
at any point without leaving anything to unwind.

### Repeated keys

Once the whole input is accepted, `vjson_parse` looks at each object in turn. It
copies the object's key entries to the unused end of the tape, sorts the copies
by the text they stand for, and compares neighbours. Equal keys end up side by
side, so that finds every repeat. Ties keep the order of the input, which is
how the first repeat is known.

The sort is a merge sort, so the work grows as `n log n` whatever the keys
are. A hash table would be faster on average, but whoever writes the input could
make it slow. Keys are compared one character at a time straight from the
input, reading escapes on the way, so nothing is decoded into a buffer. No
comparison costs more than the shorter key does.

The copies need two spare tape entries for each key of an object. A key, its
colon and its value take at least four bytes, plus a comma or bracket, so a tape
as long as the input always has room. `Document.spare` proves it.

## Buffer contract

The [C API](include/vjson.h) takes lengths in bytes and tape capacity in
entries. The source must be readable and the destination readable and writable for
its full size. The ranges must be disjoint and must not wrap past the end of the
address space. Until the call returns, no other thread may write to the
destination. The open entries of a tape hold links that the parser follows without
checking them again.

For the same reason every entry needs memory of its own. The proofs assume that a
store changes only the bytes it is addressed to. If the tape maps the same memory
twice, as a mirrored ring buffer does, a store changes two entries, and the parser
can follow a wrong link out of the tape. The library doesn't check for this.
Checking every link and entry made the strict parser up to 13 percent slower and
would only help callers who break this rule.

The source must not change until you are done with the tape. If someone else can
write to it, copy it first and use only the copy. The library does not do this for
you.

A change makes the result meaningless, and the bound of `n log n` on the time no
longer holds. Someone who changes the input at the right moments can [keep the
call busy](#steps) for minutes with a few kilobytes. What is still proven is that
the call finishes and stays in bounds, and that `ParseInRange` and
`UnescapeInRange` in [Contract.lean](lean/VJson/Contract.lean) hold. A positive
result is at most `n` and fits the capacity, and each of its entries has `start < n`
and `0 < stop ≤ n`. An error offset is at most `n`. So the call itself cannot corrupt
memory, but don't use the tape.

A load of 16 bytes may see some of another thread's changes and not others. That is
covered too. The proof holds for any change just before any instruction, and what
such a load sees is what it would have seen after one of those.

| Operation on `n` input bytes | Space to reserve | Return value |
| --- | --- | --- |
| `vjson_parse(tape, capacity, src, n)` | `capacity` entries of 8 bytes | Entries on the tape if positive, `0` if it is too short, `-(offset + 1)` if malformed or a key is repeated |
| `vjson_parse_allow_duplicates(...)` | The same | The same, but a repeated key is no error |
| `vjson_unescape(dst, src, n)` | `n` bytes | Bytes written |

**Parse.** A capacity of `n` entries always suffices, and then the result is
never `0`. On 32-bit targets, make sure that `8n` does not overflow before you
allocate it. Real documents usually need fewer than `n / 4`. The bindings try
`n / 4 + 64` first and `n` if that fails. What follows the last entry is
unspecified, because the keys were sorted there. A result of `0` says nothing
about the rest of the input.

`vjson_error_offset` gives the offset of the first byte that no valid document
could have there, or `n` if the input ended too early. If the input is valid
apart from repeated keys, it is where the first repeated key starts, in the first
object that has one. Repeats are looked for last, so in `{"a":1,"a"` the error is
that the input ended, and no more input can help. To tell the two apart, see whether
`vjson_parse_allow_duplicates` accepts the input, as the bindings do for their
error messages. That variant needs no spare entries and, on success, leaves what
follows the last one as it was. All of this is proven.

Every function returns `VJSON_TOO_LARGE` for more than `VJSON_MAX_INPUT`
(2,147,483,646) bytes, without reading them. The assembly routines and the
WebAssembly exports behind them don't check this, and need it. They are
internal. The parsers also return it for a tape that is larger than the address
space, since the caller's size must then have overflowed. On 32-bit targets, with
`n` entries, there is no room for the tape above about 477 MB of input.

**Unescape.** Pass the inside of a string from the tape, the `stop - start - 2`
bytes from `start + 1`. Lean proves that this is always text the decoder is
right about. Without a backslash the result is a copy, so callers can skip it.
For any other input the bytes are meaningless, but depend only on that input.

### Bindings

Each binding makes one pass over the finished tape with an explicit stack on
the heap, so building a deeply nested value cannot exhaust the call stack. Using
one can. JavaScript raises an error then. So does Python, except in threads with
[small stacks](python/README.md), where it can crash. Go ends the program, so the
Go package refuses more than 10,000 levels, as `encoding/json` does. In Java,
`toString`, `equals` and `hashCode` throw a `StackOverflowError`.

- **[Go](go/verifiedjson.go)** returns `nil`, `bool`, `string`, `json.Number`,
  `[]any` and `map[string]any`. It checks for size overflow before each
  tape allocation. Available memory can still be much smaller.
- **[Python](python/README.md)** returns the types the `json` module does.
  Mutable inputs are copied, because validating and building both read them.
- **[TypeScript](typescript/README.md)** returns the values `JSON.parse` does.
  It copies the input and the tape out of WebAssembly memory before building,
  so a number callback can call `parse` again. String values are built from the
  bytes. Engines make a slice of the input a pointer into it, V8 from 13
  characters and JavaScriptCore from 3, and one string that you keep would then
  keep the whole document. Arrays are built when they close, at their exact size,
  since one that grows keeps room for 17 elements. An instance that grew past 64
  MiB is dropped, because WebAssembly memory cannot shrink. The proven bound on
  the time ends at the tape. V8 can take much longer to [build objects with very
  long names](typescript/README.md#limits).
- **[Java](java/README.md)** returns `null`, `Boolean`, `String`, `JsonNumber`,
  `ArrayList` and `LinkedHashMap`. It runs the [generated class](#target-guide)
  instead of native code. It copies a `byte[]` first, because the proofs for Java
  assume that the input doesn't change. The tape is two `int[]`, one for each column.

All of them use the parser that rejects repeated keys, so they never see an object
that has one and don't check again. Keys are compared as text, without folding case
or normalizing Unicode. If the next reader of the data does either, as
`encoding/json` does when it fills a struct, or ends keys at a NUL character, as
many C libraries do, check what that reader produces.

### Numbers

RFC 8259 puts no limit on numbers, and neither does the parser. The packages
have to choose a type.

| Input | Go | Python | TypeScript | Java |
| --- | --- | --- | --- | --- |
| By default | `json.Number`, the exact text | `int` or `float` | `number` | `JsonNumber`, the exact text |
| `12345678901234567890` | Exact | Exact | Rounded to a double | Exact |
| `1e400` | The text; converting it fails | Rejected | Rejected | The text; `doubleValue` fails |
| `1e-400` | The text; converting it gives 0 | `0.0` | `0` | The text; `doubleValue` gives 0 |
| `-0` | The text | `0` | `-0` | The text |
| 5,000 digits | The text | Rejected, past [CPython's limit](https://docs.python.org/3/library/stdtypes.html#int-max-str-digits) | Rejected | The text |
| To choose yourself | Convert the text | `parse_int`, `parse_float` | `number` option | Second argument |

## Reading the proofs

Read them from the outside in.

1. **The promise.** `strict_correct`, `parse_correct` and `unescape_correct` in
   each target's `Proof.lean` say what holds for any call that satisfies `Call`.
   The first is `vjson_parse`, the second `vjson_parse_allow_duplicates`.
   [Contract.lean](lean/VJson/Contract.lean) defines their results, `StrictOK`,
   `ParseOK` and `UnescapeOK`. [Strict.lean](lean/VJson/Strict.lean) and
   [Outcome.lean](lean/VJson/Outcome.lean) prove that the first two leave exactly
   one answer for each input and capacity. `StrictOK.iff` is the short version:
   with enough room, the result is positive exactly for the documents in which
   no object repeats a key. `StrictOK.same_tape` adds that the tape is the same
   on every target.
2. **The meaning.** [Spec.lean](lean/VJson/Spec.lean) defines JSON as grammar
   rules close to those of RFC 8259. Each rule also gives the tape of what it
   describes. `Document src t` says that `src` is a document with tape `t`.
   `Document.wellFormed` in [Tape.lean](lean/VJson/Tape.lean) lists what a
   reader of the tape may rely on, and `Document.utf8` in
   [Utf8.lean](lean/VJson/Utf8.lean) says that documents are valid UTF-8.
   `Repeats` in [Keys.lean](lean/VJson/Keys.lean) says what a repeated key is.
   `Document.keys` and `Document.sameText` in [Strict.lean](lean/VJson/Strict.lean)
   show that this covers every object, and that keys are the same exactly when
   they decode to the same bytes. [Plain.lean](lean/VJson/Plain.lean) defines the
   accepted texts a second time, as a grammar that knows nothing of tapes or
   offsets, and `strict_iff` proves that the two agree on every input.
3. **The mathematics.** [Automaton.lean](lean/VJson/Automaton.lean) is the
   parser as a function on lists. `sound` proves that what it accepts is a
   document. `complete_run` proves that it accepts every document whose tape
   fits. `Document.unique` follows: a document has exactly one tape.
   [Viable.lean](lean/VJson/Viable.lean) proves that whatever a running
   automaton has read can still become a document, by constructing one. That is
   what makes error offsets exact. [Dup.lean](lean/VJson/Dup.lean) proves that
   equal neighbours in sorted order are all the repeats there are, and
   [KeyFacts.lean](lean/VJson/KeyFacts.lean) bounds how many keys there can be
   and how long they are together.
4. **The program.** `parse_runs` in
   [ParseProof.lean](lean/VJson/Core/ParseProof.lean) proves that each turn of
   the portable loop is one step of the automaton, in bounds. `unescape_runs`
   does the same for the string decoder. `parseStrict_runs` in
   [StrictProof.lean](lean/VJson/Core/StrictProof.lean) adds the check for
   repeated keys, built on `next_runs` (reading a character), `compare_runs`,
   `mergeLoop_runs` and `sort_runs`.
5. **The targets.** [Lower.lean](lean/VJson/Lower.lean) proves once that
   translating every instruction correctly translates every program correctly.
   Each target's `sound` supplies that for its instructions. `count_block` is the
   part about vectors, built on [Lanes.lean](lean/VJson/Lanes.lean): one bit
   for each ordinary byte, plus one, has its lowest set bit where the run ends.
6. **Changing input.** `strict_changing`, `parse_changing` and
   `unescape_changing` in each target's `Changing.lean` take any function `env`
   that rewrites the input before every single instruction. `Isa.disturbed` in
   [Machine.lean](lean/VJson/Machine.lean) says what running in such a world
   means, and `Layout.InputChanged` what may change. The proofs rest on two
   ideas. The parser never relies on a byte still being what it was when it was
   read, so it cannot tell that the input changes
   ([Disturb.lean](lean/VJson/Disturb.lean)). The check for repeated keys reads
   keys again, so it bounds every read by the end of the key
   ([ChangingStrict.lean](lean/VJson/Core/ChangingStrict.lean)). Java has no such
   theorems.

`M.Exec ok p s u c` in [Machine.lean](lean/VJson/Machine.lean) says that program
`p` goes from state `s` to `u` in `c` steps, with permission `ok` checked
**before** every instruction. An instruction without permission has no
execution at all, so proving that an execution exists proves that every step
was allowed. `Runs.every` adds that there is no other execution.

The permission has two parts. A `Layout` in [Mem.lean](lean/VJson/Mem.lean)
lists the memory that may be read and written. It leaves out the return address,
and can also demand that every access to a word is aligned and that the output
is never read back. Loads of 16 bytes may start anywhere. `confined` in each
native `Isa.lean` lists the registers that may be read or written. Both apply to
every step, so a program cannot break a rule and then tidy up. On i686 the first
part also covers the stack pointer. It has to stay inside the frame, and the frame
may only be used at or above it, because a signal can overwrite what is below.
That rule alone would allow giving the frame back and taking it again, so
`framed_all` checks that it is opened once, first, and closed once, last.
Comparisons touch no memory, and `confined_all` checks the registers in them.

[Regression.lean](lean/VJson/Regression.lean) shows that this has teeth. It puts
harmless-looking instructions in front of the real parser, such as a load one
byte past the input whose result is ignored, a copy of the return address, or
pointing the stack pointer at the input for a moment. The combined programs
compute the right answer and have no execution.
[Satisfiable.lean](lean/VJson/Satisfiable.lean) shows the opposite for the real
programs. It applies every final theorem to an explicit call for any input, so
none of them is true only because its assumptions contradict each other.

### Steps

A step is one modeled instruction, or a comparison with its branch. Unconditional
jumps are not counted. A step takes up to three machine instructions, or seven on
WebAssembly. Only the two WebAssembly steps that check where a buffer ends take
more. In Java it is one assignment or one condition.

| Target | `vjson_parse`, at most | Allowing duplicates | String decoder |
| --- | --- | --- | --- |
| x86-64 | S(n) + 17 | 70n + 99 | 99n + 20 |
| WebAssembly | S(n) + 6 | 70n + 88 | 99n + 9 |
| AArch64 | 2 S(n) + 2 | 140n + 166 | 198n + 8 |
| ARMv7 | 2 T(n) + 10 | 96n + 130 | 198n + 16 |
| i686 | 5 T(n) + 19 | 240n + 319 | 495n + 34 |
| Java | T(n) | 48n + 60 | 99n + 3 |

S(n) is `strictSteps true` in Lean: `(62 (log₂ n + 2) + 89) n + 84`, with the
logarithm rounded down. T(n), without vectors, is `strictSteps false`:
`(62 (log₂ n + 2) + 67) n + 62`. These are proof bounds, not measurements. They
show that no input takes longer than that, not how long a typical one takes. They
charge every byte for a look at the 16 after it, although that look usually saves
the next bytes their turn.

If the input changes during the call, the bound for `vjson_parse` is
`changingSteps`, which grows a little faster than n³, because an object can then
seem to have the keys of others. That can really happen. An input of 8 KB, which
normally takes 26 microseconds on an x86-64 server, took 52 seconds while another
process kept changing it. The other parser's bound stays the same. The string
decoder may take 5 percent more, such as 104n + 20 steps on x86-64.

## Target guide

All native targets require little-endian byte order. Each has one
implementation, so there is no CPU detection. `vjson_impl()`, `verifiedjson.Impl()` in
Go and `verified_json.impl()` in Python return its name.

The lookup tables sit next to the code, so that memory has to be readable as well
as executable. On x86-64 and AArch64 every routine starts with a landing pad
(`endbr64` or `bti c`) and the object files say so, so linking the library does
not turn off branch protection or shadow stacks for a program that uses them. For
[dispatch.c](src/dispatch.c) the compiler says so, if it gets the same option as the
rest of the program, `-fcf-protection` or `-mbranch-protection=standard`. The
landing pads do nothing in the model and are not part of it.

The assembly has no unwind tables, and except on AArch64 it keeps data in the frame
pointer. While a routine runs, debuggers and profilers may not find its callers. If
one faults because the caller broke the buffer contract, a signal handler can leave
with `siglongjmp`, but not with a C++ exception.

| Target | Symbols after `vjson_parse_strict_`, `vjson_parse_` or `vjson_unescape_` | Lean namespace |
| --- | --- | --- |
| [AArch64](lean/VJson/Arm/Code.lean) | `aarch64` | `VJson.Arm` |
| [ARMv7-A](lean/VJson/Arm32/Code.lean) | `armv7` | `VJson.Arm32` |
| [x86-64](lean/VJson/X86/Code.lean) | `x86_64` | `VJson.X86` |
| [i686](lean/VJson/X86_32/Code.lean) | `i686` | `VJson.X86_32` |
| [WebAssembly](lean/VJson/Wasm/Code.lean) | exports `parse_strict`, `parse` and `unescape` | `VJson.Wasm` |
| [Java](lean/VJson/Java/Code.lean) | methods `parse`, `parseAllowDuplicates` and `unescape` | `VJson.Java` |

- **AArch64.** Writes only x0–x13 and v16–v26, all caller-saved, and never uses
  the stack. NEON is part of every AArch64 processor. The 16-byte loads need not
  be aligned, which Linux, macOS and Windows allow. Firmware that turns on strict
  alignment checking, or input in device memory, would fault.
- **ARMv7-A.** A32 code for systems with VFP registers. It borrows r4–r11 and
  keeps the caller's values in d0–d3 and its own in d4–d7, so it never uses the
  stack.
- **x86-64.** System V arguments. It borrows rbx, rbp and r12 and keeps the
  caller's values in xmm0–xmm2 and its own in xmm3–xmm13, so it never reads or
  writes the stack in the modeled body. On both x86 targets the return slot
  must be disjoint from input, output, tables, arguments and frame. SSE2 is part of every x86-64 processor.
- **i686.** Integer instructions only. Most portable registers live in a
  76-byte stack frame, and are only used at or above the stack pointer. Both
  buffers must be disjoint from the 80 bytes below the stack pointer at entry,
  the return address and the arguments.
- **WebAssembly.** Needs the 128-bit vector instructions, which every engine has had
  since 2023. The emitter writes the binary module directly.
  [vjson.wat](asm/vjson.wat) is the same module as text, and `make check-wat`
  checks that another assembler turns it into the same bytes. The tables occupy
  the first 7,296 bytes of memory. All three exports reserve the first 8,192
  bytes. They return `INT32_MIN` before access if either buffer starts in that
  prefix or extends beyond the current page count. The TypeScript wrapper
  grows memory first. The raw exports are internal. Callers must still supply
  disjoint buffers, honor the input limit and leave the tables intact.
  [Call.reserved](lean/VJson/Wasm/Proof.lean) excludes even the other exports'
  tables from writes and input changes.
- **Java.** One [class](asm/Parser.java) with a method for each routine, made of
  `int` variables, array accesses, `if` and `while`. Java checks every index and
  throws an exception if it is wrong. The proofs say that this never happens, for
  input of up to 2,147,483,646 bytes, and that the answer is the same as on the
  other targets. Comparisons are unsigned in the portable program and signed in
  Java, so each side has `Integer.MIN_VALUE` added first. Every method is small
  enough for HotSpot to compile, which leaves alone those of more than 8,000 bytes
  of bytecode. The class is not public, and
  [Json.java](java/src/main/java/me/seancassidy/verifiedjson/Json.java) is the only caller.
  The proofs assume that no other thread changes the arrays, that `start` and `stop`
  are two arrays of the same length, and that `dst` is not `src`.

## Trust boundary

| Layer | What a reviewer must check |
| --- | --- |
| Specification | [Spec.lean](lean/VJson/Spec.lean), [Keys.lean](lean/VJson/Keys.lean) and [Contract.lean](lean/VJson/Contract.lean) say what you want from a JSON parser, and `WellFormed` in [Tape.lean](lean/VJson/Tape.lean) what you want from its tape. `parseSteps`, `strictSteps` and `changingSteps` are the [bounds](#steps) on time, and `IsUtf8` in [Utf8.lean](lean/VJson/Utf8.lean) is what `Document.utf8` speaks of. [Plain.lean](lean/VJson/Plain.lean) is a second opinion on structure and repeated keys. It shares the rules for characters, numbers and white space with Spec.lean. |
| Machine model | `Exec` and `disturbed` in [Machine.lean](lean/VJson/Machine.lean), memory and permissions in [Mem.lean](lean/VJson/Mem.lean), vector registers in [Vec.lean](lean/VJson/Vec.lean), `step`, `test` and `ok` in each `Isa.lean`, `confined` in each native one, and `onMem` in each `Changing.lean` match the hardware, the WebAssembly standard or the Java Language Specification. [Tests](#checking-the-instruction-models) support this for `step`, `test` and the printers. |
| Translation | [Emit.lean](lean/Emit.lean), [Print.lean](lean/VJson/Print.lean), the printer in each `Isa.lean`, `funcs` and the encoder for WebAssembly, the assembler, the linker and `javac` preserve instruction meaning, labels and tables. |
| Environment | `Call` and `Saved` in each `Proof.lean` describe the platform's calling convention, and the caller provides the mapped buffers, stack and return address that `Call` asks for. In a browser or Node, the WebAssembly engine is trusted too, and in Java the virtual machine. |
| Bindings | [dispatch.c](src/dispatch.c) and the code that turns a tape into objects. A bug there can still corrupt memory in C or return wrong values. It only ever sees accepted documents, whose tapes satisfy `WellFormed`. |

Every definition and theorem uses only `propext`, `Classical.choice` and
`Quot.sound`. [Axioms.lean](lean/Axioms.lean) checks all of them from outside the
library and fails the build if that changes. `make check-asm` has `leanchecker`
check the finished proofs of every module again. It is a separate program, but uses
the same kernel.

Compiled code writes the files in `asm/`, and a definition can be compiled as
something other than what the kernel checked. So `make check-asm` also runs
[Shipped.lean](lean/Shipped.lean), in which the kernel itself computes every byte of
the assembly, `vjson.wasm` and `Parser.java` from the programs in the theorems. That
takes the Lean compiler out of what you have to trust. For the model tests, which
run compiled definitions, Axioms.lean refuses the known ways to replace one.

These definitions were reviewed in December 2026 by five AI agents, and the
vector instructions by a sixth and those for Java by a seventh. Each was told to
find where the definitions are wrong or the theorems say less than this guide
does. That is not a substitute for a reviewer who knows Lean and did not write
any of it.

### Checking the instruction models

`make model-vectors` uses the models to predict what instructions do. `make
test-model` runs the real ones and compares every byte of memory and every
register the shipped programs use. AArch64 and x86-64 run on a processor, ARMv7
and i686 under QEMU unless the machine is one, WebAssembly in Node, and Java in
a JVM that interprets, then compiles with C1, then with C2. For each target
there are about 21,000 to 29,000 random machine states. They cover every
instruction and comparison in the shipped programs, about 250 random variants,
and 150 random programs with branches and loops. Case identity comes from
instruction constructors and operands. Generation fails if distinct shipped
cases print identically. Wasm also checks for binary encoding collisions. For
Java, about 600 of the states have a wrong index. The model has to predict the
exception.

The predictions come from an interpreter that [Eval.lean](lean/VJson/Eval.lean)
proves equivalent to `Exec`, so the tests exercise the semantics the theorems
use. Thirty-four deliberate mistakes in the models and printers, such as a
swapped operand, a missing shift mask or a comparison of lanes of the wrong
size, were all caught. A mistake that damages a register the programs don't use
would not be. [tests/registers.c](tests/registers.c) looks for that. It fills
every register a routine has to preserve with random values, calls it directly
and compares.

In December 2026 an AI agent also compared the models with the official
descriptions, one instruction at a time, and found no difference. For AArch64 and
ARMv7 it proved in Lean that all but one of the shipped instructions do in every
state what Arm's machine-readable specification says. The other, `adr`, and the
instructions of the other targets were compared on chosen states: x86-64 and i686
on a processor, WebAssembly in the reference interpreter of the standard. Those
proofs and scripts are not part of this repository.

## Building and testing

Run `make` targets from the repository root. Native builds need a C compiler,
an assembler and `ar`. On x86-64, GNU binutils must be 2.29 or later. The proof
build uses `elan` and the [repository's pinned Lean version](lean/lean-toolchain).

| Command | Purpose |
| --- | --- |
| `make` | Build `build/<arch>/libvjson.a` from the checked-in assembly and C entry points. |
| `make shared` | Build `libvjson.dylib` on macOS, `libvjson.so` on Linux or `vjson.dll` on Windows in the same directory. |
| `make proofs` | Run `lake build` under `lean/`, including the regressions. |
| `make check-asm` | Build the proofs, emit to a separate directory and compare. Then have the kernel compute the same files, and replay the proofs with `leanchecker`. |
| `make asm` | Regenerate the checked-in code after editing Lean, then run `make sync-go sync-ts sync-java`. |
| `make sync-go`, `make sync-ts`, `make sync-java` | Refresh the copies in `go/`, `typescript/` and `java/`. |
| `make check-go`, `make check-ts`, `make check-java` | Fail if those copies differ from the originals. |
| `make model-vectors` | Predict instruction results with the Lean models. Needs Lean. |
| `make test-model`, `make test-model-wasm`, `make test-model-java` | Compare those predictions with the processor, with Node's WebAssembly engine, or with the JVM. |
| `make check-wat` | Assemble `vjson.wat` with `wat2wasm` and compare it with `vjson.wasm`. |
| `make test` | Run native differential tests, guard pages, register checks and assembly checks. |
| `make test-asan` | Run a shorter pass with the C code under AddressSanitizer and UBSan. |
| `make fuzz` | Fuzz the entry points with libFuzzer, `FUZZ_SECONDS` for each of two targets (60 by default). Fails if it finds anything. |
| `make fuzz-regress` | Run the same checks on the checked-in inputs. Needs no libFuzzer. |
| `make go-test` | Run `make check-go`, then the Go tests with cgo for the selected architecture. |
| `make py-test` | Build the CPython extension in place and run the tests. Set `PYTHON` to choose an interpreter. |
| `make ts-test` | Run `make check-ts`, then the TypeScript tests. Needs Node 22.18 or later and nothing from npm. |
| `make java-test` | Run `make check-java`, then build and test the Java package. Needs Java 11 or later, and Maven, which downloads JUnit and Jackson for the tests. |
| `make fuzz-packages` | Fuzz the packages for `FUZZ_SECONDS`, 60 unless you set it. See [below](#fuzzing-the-packages). |
| `make bench` | Measure native throughput. |

`make check-asm` needs about 7 GB of memory, and more if there are many cores.

`npm ci && npm run build` in `typescript/` compiles the package. `npm run bench`
there compares with `JSON.parse`.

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
code, tests Linux, macOS and Windows on both 64-bit architectures, runs the
32-bit targets under QEMU, checks the instruction models everywhere but on
Windows and Intel Macs, and tests the TypeScript package on Linux and Windows
and the Java package on all three. It uses GitHub-hosted runners and no secrets.

### Windows

Build with GCC or Clang from MinGW-w64, for example in an MSYS2 shell. The
Makefile recognizes Windows from the compiler, so cross builds work too, and
`RUN=wine` runs their tests. Output goes to `build/windows-<arch>/`.

```sh
make test ARCH=x86_64 CC=gcc
make test ARCH=aarch64 CC=clang AR=llvm-ar
make test ARCH=x86_64 CC=x86_64-w64-mingw32-gcc AR=x86_64-w64-mingw32-ar RUN=wine
```

The x86-64 assembly keeps its System V arguments on every OS. Windows passes
arguments in other registers and expects calls to preserve `rdi`, `rsi` and
`xmm6–xmm15`. The `sysv_abi` attribute in [dispatch.c](src/dispatch.c) makes
the C compiler move and save them, so that conversion is trusted, not proven.
Call the functions in [vjson.h](include/vjson.h), never the assembly symbols.
`vjson.dll` exports only the former. On ARM64 both conventions match.

If a caller breaks the buffer contract and an x86-64 routine faults, an exception
handler up the stack can see wrong values in `rbx`, `rbp` and `r12`.

MSVC cannot build the library. 32-bit Windows builds stop with an error.
On x86-64, `python -m pip install .` works with the standard Windows Python
when MinGW-w64's `gcc` is on `PATH`. The Python package is untested on ARM64
Windows.

### Releasing

[The release workflow](.github/workflows/release.yml) builds and tests what the package
indexes take: Python wheels and the source package, the npm package and the files for
Maven Central. It publishes nothing. A `v*` tag starts it, and so does the button in the
Actions tab. The `release` artifact has all files and their checksums.

1. Set the version in [pyproject.toml](pyproject.toml), [package.json](typescript/package.json)
   and [pom.xml](java/pom.xml). The workflow refuses to run if they differ, or if the tag
   does.
2. Push the tags `v<version>` and `go/v<version>` for the same commit. Go reads the second,
   because its module is in a subfolder.
3. Download the artifact, and upload the wheels, the source package and the npm package.
4. Maven Central wants every file signed. [java/sign.sh](java/sign.sh) signs what is in
   `verified-json-<version>-maven-unsigned.tar.gz` with your GPG key and makes the zip to
   upload.

### Test coverage

- [The C suite](tests/test.c) compares with [a separate recursive-descent
  parser](tests/ref.h) on result, error offset and tape. It covers every byte
  value at every position of six documents, every two-byte UTF-8 prefix, every
  `\u` escape, 100,000 random and damaged documents, and nesting a million
  levels deep, both intact and broken. For repeated keys it covers every Unicode
  character against its escaped form, every triple of 29 awkward keys, 20,000
  objects of up to 140 keys, and objects of 100,000 keys. The hand-written,
  random and many-key documents run with several tape sizes, including the
  smallest that is enough, between inaccessible pages and with a read-only
  source. The exhaustive loops use one tape size and ordinary buffers. On x86-64
  Windows the suite checks that calls preserve rbx, rbp, rdi, rsi, r12 and
  xmm6–xmm15. The routines cannot name r13–r15 at all.
- [The register test](tests/registers.c) calls the routines 60,000 times without
  the C code in between, on valid, damaged and random input. It and the next one
  don't run on Windows.
- [The changing-input test](tests/changing.c) rewrites the input from another
  thread during two million calls, with every tape size and both buffers next to
  inaccessible pages.
- [Go tests](go/vjson_test.go) compare with `encoding/json`.
  [Python tests](python/tests/test_verified_json.py) compare with `json`, and cover
  leaks, callbacks that change the input, and running out of memory at every
  allocation.
  [TypeScript tests](typescript/test/verified-json.test.ts) compare with `JSON.parse`, and
  cover prototype pollution, callbacks that parse again, objects that lie about
  their length, big-endian hosts, and memory that a value or a name could take.
  [Java tests](java/src/test/java/me/seancassidy/verifiedjson/JsonTest.java) compare with
  Jackson on 40,000 random documents, and cover number conversions, callbacks that
  parse again, and deep nesting.

### Fuzzing

Nothing proves that the C entry points, the printers and the assembler are
right, or that [the header](include/vjson.h) describes what they do. The
[fuzz targets](fuzz/), one for [both parsers](fuzz/parse.c) and one for
[the string decoder](fuzz/unescape.c), check its promises on inputs of up to 4
KiB that nobody chose.

`make fuzz` needs a Clang that comes with libFuzzer. Homebrew's does and Apple's
does not. Set `FUZZ_CC` if it isn't found. An input that fails is saved in
`build/<arch>/fuzz/found`, and `build/<arch>/fuzz/parse <file>` runs it again.
Interesting inputs are kept under `build/` too, so the next run continues from
there. A fuzzer that finds something crashes over and over, and macOS opens a
window for each crash, so a Linux machine or VM is the better place for it.

- **Checks.** A document is parsed with a tape as long as the input, with the
  shortest tape that is enough, with one entry less and with a random size. If
  it is shorter than 24 bytes, every size is tried. Result, offset and tape must
  match the [reference parser](tests/ref.h), and the two entry points must agree
  with each other. The source is mapped read-only, both buffers sit against
  inaccessible pages, and the tape starts out with different contents each time.
  The bound on the running time is checked by counting blocks of code, not with
  a clock.
- **Coverage.** Compilers can instrument C but not assembly, so
  [cover.awk](fuzz/cover.awk) makes a second copy of the AArch64 or x86-64 code
  that counts every block it enters and every table entry it reads. The tables
  hold the automaton, so libFuzzer can tell when an input takes a transition
  that no other has. The copy guides the search and counts the steps. The
  shipped assembly gets all the other checks.
- **Mutations.** Random bytes rarely make a valid document, so
  [mutate.c](fuzz/mutate.c) mostly changes one so that it stays valid. It
  repeats keys in other spellings, makes near misses, adds up to 258 members to
  an object and nests values deeply.
- **A second opinion.** `make fuzz FUZZ_TARGETS=simdjson` compares every value
  and the first repeated key with simdjson, if it is installed.

A corpus file is only the text to parse. Tape sizes and buffer positions come
from a hash of it. `make fuzz-regress` runs the checks on the
[checked-in ones](fuzz/corpus) with any compiler, and
`FUZZ_ROUNDS=1000` adds that many mutations of each, always the same. Use that
for ARMv7 and i686, for which `make fuzz` has no coverage.

To see that the fuzzer works, 24 deliberate mistakes were made one at a time: 4
in [dispatch.c](src/dispatch.c), 15 in the AArch64 assembly and 5 in the
reference parser. Each was found within 12 seconds, in three runs out of three.
Of 150 random changes to single instructions, 130 were found, `cover.awk`
refused 5, and the other 15 change nothing that a caller is promised.
Within a quarter of an hour on an Apple M5 Pro, the search took all 2,025
transitions of the automaton and entered every block of both parsers but one.
That one would need two neighbouring keys to be in the wrong order after the sort.

### Fuzzing the packages

The proofs end at the tape. `make fuzz-packages` looks for mistakes in the code
that turns it into values. It splits its time between four targets, which you
can also run alone.

| Target | Compares |
| --- | --- |
| `make fuzz-go` | [Go](go/fuzz_test.go) with `encoding/json`, using Go's own fuzzer on raw bytes and on decisions about a document's structure |
| `make fuzz-py` | [Python](python/tests/fuzz.py) with `json`, for every type of input |
| `make fuzz-ts` | [TypeScript](typescript/test/fuzz.ts) with `JSON.parse`, for strings, bytes and shared memory |
| `make fuzz-compare` | [The four packages](python/tests/compare.py) with each other, on values, exact numbers, error messages and offsets |

Half of the documents are damaged. The rest hold repeated keys in different
spellings, names such as `__proto__`, numbers at the edge of what a double can
hold, every escape, or thousands of levels or entries. The built-in parsers
are corrected for what they let by: repeated keys, malformed Unicode, `NaN` and
numbers that are too large. `encoding/json` and `JSON.parse` also check offsets:
everything before the offset must be the start of some document, and one more
byte must rule that out. `json` cannot tell, so `make fuzz-compare` checks
Python's offsets against Go's. It makes one exception, for Go's limit on
nesting. In Python and TypeScript, callbacks parse again, overwrite the input and
throw.

The Python fuzzer compares reference counts with those of the values that `json`
builds, looks for memory that every call leaves behind, and uses CPython's
debug allocator. On Linux, `make fuzz-py-asan` runs it with the extension
under AddressSanitizer and UBSan.

Any difference, crash or hang fails the target. The report has the seed, the
command that repeats it, and an input cut down as far as it would go. Go's fuzzer
names an entry of its corpus instead of a seed, and writes new ones to
`go/testdata/fuzz/`. `make go-test`, `py-test` and `ts-test` each run a few
thousand documents from fixed seeds.

Twenty-seven mistakes planted one at a time, such as a missing `Py_DECREF`,
a tape that is too short, or assignment to inherited names, were all found.

## Performance

[BENCHMARK.md](BENCHMARK.md) compares verified-json with other parsers on common
documents. This chapter looks at what makes it fast or slow.

Measured on an Intel Xeon Platinum 8375C. The C column is the [reference
parser](tests/ref.h) from the tests, compiled with `-O2`.

| Document, about 4 KiB | `vjson_parse`, GB/s | Allowing duplicates, GB/s | C reference, GB/s |
| --- | ---: | ---: | ---: |
| Records | 0.33 | 0.57 | 0.31 |
| Numbers | 0.46 | 0.49 | 0.24 |
| English prose | 3.10 | 3.22 | 0.88 |
| Multilingual text | 0.65 | 0.66 | 0.67 |

An Apple M5 Pro is about twice as fast, with 7.1 GB/s for the prose and 0.7 GB/s for
the records. The C reference gains more there, and is about twice as fast as
`vjson_parse` on records and multilingual text. It allows duplicates. Looking for
them costs the most on one large object whose keys are in random order. With keys
of seven digits, the Xeon read 1 MB of that at 0.031 GB/s and 16 MB at 0.021,
against 0.52 when duplicates are allowed. Long keys that begin alike were as slow.
Keep that in mind when you choose a size limit for input you don't trust.

Taking 16 bytes at a time made the prose 7 times as fast and the records 14 to 19
percent faster. Text without any ASCII letters lost 3 percent, because every
space in it starts a look that finds nothing. Such text still waits for a lookup
at every byte. It would need UTF-8 validation with vectors, which is a much
larger proof.

The packages also build objects. These runs parse about 100 KB on an Apple M5 Pro.

| Package | Records, MB/s | Built-in, MB/s | Prose, MB/s | Built-in, MB/s |
| --- | ---: | ---: | ---: | ---: |
| Go, `encoding/json` 1.27 | 213 | 89 | | |
| Python 3.15, `json` | 203 | 257 | 2,345 | 1,469 |
| TypeScript on Node 26, `JSON.parse` | 163 | 658 | 723 | 2,773 |

None of these three built-in parsers rejects repeated keys, but Go 1.27's
`encoding/json/v2` does. The machine had other work to do, so take these as
ratios. On multilingual and escape-heavy documents, TypeScript was 7 to 13 times
slower than `JSON.parse`, and up to 17 times on Linux. Long strings without ASCII
letters took up to 45 times as long.

In December 2026 about 160,000 kinds of small documents were searched for ones that
cost far more memory or time than their size suggests. The most a call needed for
each byte of input was 8 bytes in C, 81 in Go, 78 in Python and about 120 in
TypeScript on Node. Go needs the same for `encoding/json`. Java came later, and was
only tried on a few extreme shapes. They took up to about 90 bytes. No time grew
faster than `n log n`. But none of those documents had names of more than 16,383
characters, for which V8 needs time that grows [with the square of the
size](typescript/README.md#limits).
