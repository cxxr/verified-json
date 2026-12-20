import assert from "node:assert/strict";
import { test } from "node:test";
import { parse, VJsonError } from "../src/index.ts";
import { wasm } from "../src/wasm.ts";

const utf8 = (text: string) => new TextEncoder().encode(text);

test("input ceiling counts UTF-8 bytes and never accepts a truncated prefix", () => {
  for (const input of ['"é😀"', utf8('"é😀"')]) {
    assert.equal(parse(input, { maxInputBytes: 8 }), "é😀");
    assert.throws(() => parse(input, { maxInputBytes: 7 }), RangeError);
  }
  assert.throws(() => parse("a".repeat(1000) + "\ud800", { maxInputBytes: 1 }), RangeError);
  assert.throws(() => parse("0😀", { maxInputBytes: 3 }), RangeError);
  for (const name of ["maxInputBytes", "maxKeyBytes", "maxTotalKeyBytes"]) {
    for (const value of [-1, NaN, 0.5, 2 ** 53]) {
      assert.throws(() => parse("0", { [name]: value }), RangeError);
    }
  }
});

test("bound key bytes after unescaping and before constructing a property", () => {
  for (const key of ["é😀", "\\u00e9\\ud83d\\ude00", "é\\ud83d\\ude00"]) {
    const text = `{"${key}":1}`;
    for (const input of [text, utf8(text)]) {
      assert.deepEqual(parse(input, { maxKeyBytes: 6 }), { "é😀": 1 });
      let calls = 0;
      assert.throws(() => parse(input, { maxKeyBytes: 5, number: () => ++calls }),
        (e) => e instanceof VJsonError && e.offset === 1);
      assert.equal(calls, 0);
    }
  }
  const value = "a".repeat(16_390);
  assert.deepEqual(parse(`{"":"${value}"}`, { maxKeyBytes: 0, maxTotalKeyBytes: 0 }), { "": value });
  assert.throws(() => parse('{"__proto__":null}', { maxKeyBytes: 8 }), /key is too long/);
  assert.deepEqual(parse('{"__proto__":null}', { maxKeyBytes: 9 }), { ["__proto__"]: null });
});

test("total key budget spans nested objects and survives callbacks", () => {
  const doc = '{"é":1,"a":[{"\\u00e9":2}]}';
  const options = { maxTotalKeyBytes: 4, number: (s: string) => {
    options.maxTotalKeyBytes = Infinity;
    return Number(s);
  } };
  for (const input of [doc, utf8(doc)]) {
    options.maxTotalKeyBytes = 4;
    const offset = doc.indexOf('"\\u00e9"');
    assert.throws(() => parse(input, options),
      (e) => e instanceof VJsonError && e.offset === (typeof input === "string" ? offset : offset + 1));
    assert.deepEqual(parse(input, { maxTotalKeyBytes: 5 }), { é: 1, a: [{ é: 2 }] });
  }
});

test("keys of any length are accepted unless there is a limit", () => {
  for (const width of [16_383, 16_384, 100_000]) {
    const prefix = "a".repeat(width - 1);
    const doc = `{"${prefix}0":1,"${prefix}1":2}`;
    for (const options of [undefined, {}, { maxKeyBytes: Infinity }, { maxKeyBytes: width }]) assert.deepEqual(parse(doc, options), JSON.parse(doc));
    assert.throws(() => parse(doc, { maxKeyBytes: width - 1 }), /key is too long/);
  }
});

test("raw Wasm exports protect every table and check page bounds before access", () => {
  const module = new WebAssembly.Module(Uint8Array.from(atob(wasm), (c) => c.charCodeAt(0)));
  const { memory, parse, parse_strict, unescape } = new WebAssembly.Instance(module).exports;
  const bytes = new Uint8Array(memory.buffer);
  const src = 8192;
  const tables = bytes.slice(0, src);
  const invalid = -0x80000000;
  bytes.set([4, 48], src);
  assert.equal(parse_strict(8200, src, 2, 2), -1);
  for (const dst of [0, 3136, 6784, src - 1]) {
    assert.equal(parse(dst, src + 1, 1, 1), invalid);
    assert.equal(parse_strict(dst, src + 1, 1, 1), invalid);
    assert.equal(unescape(dst, src + 1, 1), invalid);
  }
  assert.deepEqual(bytes.subarray(0, src), tables);
  assert.equal(parse_strict(8200, src, 2, 2), -1);
  assert.equal(parse(8200, src - 1, 1, 1), invalid);
  assert.equal(parse(8200, src + 1, 1, 0x20000000), invalid);
  assert.equal(parse(0xfffffff8, src + 1, 1, 2), invalid);
  assert.equal(parse(65528, src + 1, 1, 1), 1);
  assert.equal(parse_strict(65529, src + 1, 1, 1), invalid);
  assert.equal(unescape(8200, 65536, 1), invalid);
  assert.equal(unescape(65536, src + 1, 1), invalid);
  memory.grow(1);
  assert.equal(unescape(65536, src + 1, 1), 1);
  assert.equal(new Uint8Array(memory.buffer)[65536], 48);
});
