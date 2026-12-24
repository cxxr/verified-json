# verified-json for TypeScript

Strict JSON with a parser that is proven correct in Lean, compiled to WebAssembly. No
dependencies and no native code.

```sh
npm install verified-json
```

The package called `vjson` on npm is a different one.

```ts
import { parse, JsonError } from "verified-json";

parse('[1, 2.5, "a", null, {"b": true}]'); // from a string
parse(new Uint8Array(await request.arrayBuffer())); // or from UTF-8 bytes
parse("[9007199254740993]", { number: BigInt }); // [ 9007199254740993n ]

try {
  parse("[1,]");
} catch (error) {
  if (error instanceof JsonError) console.log(error.offset); // 3
}
```

`parse` throws `JsonError`, a subclass of `SyntaxError`, on

- anything RFC 8259 does not allow
- malformed UTF-8, a byte order mark and unpaired surrogates, including
  escapes such as `"\ud800"`, which `JSON.parse` accepts
- duplicate keys in an object, where `JSON.parse` keeps the last
- numbers too large for a double, which `JSON.parse` turns into `Infinity`
- keys over a [limit](#limits) that you set

`offset` is an index into a string input, or a byte offset into byte input.
A `"__proto__"` key becomes an ordinary property and never changes a prototype.

By default numbers are converted with `Number`, so integers above 2^53 are
rounded, as with `JSON.parse`. The `number` option receives the exact text. An
error it throws reaches you as it is. `{ number: BigInt }` throws a plain
`SyntaxError` for `1.5`, for example, so don't assume that every error is a
`JsonError`.

## Limits

```ts
parse(input, { maxInputBytes: 1_048_576, maxKeyBytes: 16_383, maxTotalKeyBytes: 65_536 });
```

All three are off unless you set them. They count bytes of UTF-8, and keys after
their escapes are decoded, so `"é"` and `"\u00e9"` both count as two. A larger input
throws a `RangeError`, before anything is parsed. A key that is too long, or that
takes all keys together over their limit, throws a `JsonError`. Your `number`
function may have seen the numbers before it by then.

**Set `maxKeyBytes` to 16,383 if you accept many megabytes from people you don't
trust.** V8, the engine of Node and Chrome, hashes longer names by their length
alone. If many of them are equally long, it compares each with the others, and the
time grows with the square of the size. An object of 17 MB took 0.3 seconds and one
of 34 MB took 1.0. `JSON.parse` has the same weakness.

A call copies the input into WebAssembly memory and adds 2 to 8 bytes there for
each byte of input. It throws a `RangeError` if that comes to more than 4 GiB or
the engine has no more to give. The text must also fit in one string, even if you
pass bytes. V8 stops at about 537 million characters, with an error of its own.

The values can take much more. For the worst documents we found, nested objects
with a digit as their only name, a call needed about 120 bytes for each byte of
input. Node ends the process when its heap is full, and `try` cannot prevent that.
So limit the size of what you accept before parsing it.

It is slower than the engine's built-in `JSON.parse`, by about 3 to 17 times in
[our measurements](https://github.com/cxxr/verified-json/blob/main/IMPLEMENTATION.md#performance). Some documents take longer:
up to about 45 times for long strings without ASCII letters, and 30 times, or 100
in Bun, for an object whose names share a long beginning. The package is meant for
input you do not trust. In browsers, a Content Security Policy must allow
`'wasm-unsafe-eval'`. Cloudflare Workers only compile WebAssembly while they
start, so call `parse` once at the top level there, and use a compatibility date
of 2025-06-01 or later.

The package needs an ES2024 runtime with WebAssembly SIMD, such as Node 20. In
[the repository](https://github.com/cxxr/verified-json), `make ts-test` runs the tests with Node 22.18 or later.
