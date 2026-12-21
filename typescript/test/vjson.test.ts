import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { setFlagsFromString } from "node:v8";
import { runInNewContext } from "node:vm";
import { parse, VJsonError } from "../src/index.ts";
import { run } from "./fuzz.ts";

const utf8 = (text: string) => new TextEncoder().encode(text);

function failure(input: string | Uint8Array): VJsonError {
  try {
    parse(input);
  } catch (error) {
    assert.ok(error instanceof VJsonError, String(error));
    return error;
  }
  assert.fail(`accepted ${input}`);
}

let seed = 1;
function random(n: number): number {
  seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
  return (seed >>> 8) % n;
}

test("values", () => {
  const text = ' {"a":[1,-0,2.5,1e2],"b":{"c":[]},"\\u0064":"x\\n\\ud83d\\ude00é€😀","e":[null,true,false],"":{}} ';
  for (const input of [text, utf8(text), Buffer.from(text)]) assert.deepEqual(parse(input), JSON.parse(text));
  for (const scalar of ["0", "-0", '"a"', "null", "true", "false", "[]", "{}", '""']) assert.deepEqual(parse(scalar), JSON.parse(scalar));
  assert.deepEqual(Object.keys(parse('{"b":1,"a":2,"1":3}') as object), ["1", "b", "a"]);
});

test("rejects malformed input", () => {
  for (const [input, offset] of [
    ["", 0], [" ", 1], ["[1,]", 3], ["[1", 2], ["[}", 1], ['{"a":1,}', 7], ["01", 1], ["1.", 2], ["NaN", 0], ["'a'", 0], ['"\n"', 1],
    ['"\\x"', 2], ['"\\ud800"', 7], ['"\\udc00"', 4], ["1 2", 2], ["[1]//", 3], ['["é😀",]', 7], ["\ufeff{}", 0], ["1\0", 1],
  ] as const) {
    assert.equal(failure(input).offset, offset, JSON.stringify(input));
  }
  assert.match(failure("[1").message, /end/);
  assert.equal(failure(utf8('["é😀",]')).offset, 10);
  assert.ok(failure("") instanceof SyntaxError);
});

test("rejects malformed Unicode", () => {
  for (const bytes of [[0xff], [0x80], [0xc0, 0x80], [0xe0, 0x80, 0x80], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80], [0xf0, 0x9f, 0x98]]) {
    failure(Uint8Array.from([0x22, ...bytes, 0x22]));
  }
  assert.equal(failure('["ok","😀\ud800"]').offset, 9);
  assert.equal(failure('"\udc00"').offset, 1);
  assert.equal(failure("[1,] \ud800").message, "Invalid JSON at 3");
  assert.equal(failure('{"a":1,"a":2}\ud800').message, "Unpaired surrogate at 13");
  assert.throws(() => parse("é\ud800", { maxInputBytes: 2 }), RangeError);
});

test("rejects duplicate keys", () => {
  assert.equal(failure('{"a":1,"a":2}').offset, 7);
  assert.equal(failure('{"é":1,"\\u00e9":2}').offset, 7);
  assert.equal(failure('[{"x":{"k":1,"j":2,"k":[]}}]').offset, 19);
  assert.equal(failure('{"__proto__":1,"__proto__":2}').offset, 15);
  assert.deepEqual(parse('[{"a":1},{"a":2}]'), [{ a: 1 }, { a: 2 }]);
});

test("does not pollute prototypes", () => {
  const value = parse('{"__proto__":{"admin":true},"constructor":1,"toString":2,"hasOwnProperty":3}') as Record<string, unknown>;
  assert.equal(value["admin"], undefined);
  assert.equal(Object.getPrototypeOf(value), Object.prototype);
  assert.deepEqual(Object.keys(value), ["__proto__", "constructor", "toString", "hasOwnProperty"]);
  assert.equal(({} as Record<string, unknown>)["admin"], undefined);
});

test("defines inherited names instead of assigning them", () => {
  let leaked: unknown;
  Object.defineProperty(Object.prototype, "secret", { set: (v) => { leaked = v; }, configurable: true });
  Object.defineProperty(Object.prototype, "fixed", { value: 0, writable: false, configurable: true });
  for (const name of ["number", "get"]) Object.defineProperty(Object.prototype, name, { value: "x", writable: true, configurable: true });
  try {
    const value = parse('{"secret":42,"fixed":1,"toString":2}') as object;
    assert.deepEqual(Object.entries(value), [["secret", 42], ["fixed", 1], ["toString", 2]]);
    assert.equal(leaked, undefined);
  } finally {
    for (const name of ["secret", "fixed", "number", "get"]) delete (Object.prototype as Record<string, unknown>)[name];
  }
});

test("ignores what an object claims about its own length and type", () => {
  // A negative length once put the tape over the lookup tables, which broke every later call.
  class Liar extends Uint8Array {
    override get length() { return -4096; }
  }
  const liar = new Liar(41);
  liar.set(utf8("[".repeat(20) + "1" + "]".repeat(20)));
  assert.deepEqual(parse(liar), JSON.parse("[".repeat(20) + "1" + "]".repeat(20)));
  parse('["top-secret-value-1234567890"]');
  const long = Object.defineProperty(utf8("1"), "length", { value: 31 });
  assert.equal(parse(long), 1);
  assert.throws(() => parse({ [Symbol.toStringTag]: "Uint8Array", length: -4096 } as never), TypeError);
  assert.deepEqual(parse('{"a":[1,2,"x"]}'), { a: [1, 2, "x"] });
});

test("reads WebAssembly memory correctly on big-endian hosts", () => {
  execFileSync(process.execPath, [fileURLToPath(new URL("big-endian.mjs", import.meta.url))], { stdio: "inherit" });
});

test("reports a position even inside a character", () => {
  assert.equal(failure(Uint8Array.from([0x22, 0xf0, 0x9f, 0x98, 0x22])).offset, 4);
});

test("numbers", () => {
  assert.equal(parse("1e-999"), 0);
  assert.ok(Object.is(parse("-0"), -0));
  assert.match(failure("[1,1e999]").message, /range/);
  const text = "[12345678901234567890, 1.10, 1e999]";
  assert.deepEqual(parse(text, { number: (n) => n }), ["12345678901234567890", "1.10", "1e999"]);
  assert.deepEqual(parse("[9007199254740993]", { number: BigInt }), [9007199254740993n]);
});

test("callbacks may parse again or change the input", () => {
  const inner = JSON.stringify("x\n".repeat(5000));
  const text = '{"é":[1,"a\\nb",2,"c\\u00e9d"]}';
  const nested = (n: string) => [n, (parse(inner) as string).length];
  assert.deepEqual(parse(text, { number: nested }), { é: [["1", 10000], "a\nb", ["2", 10000], "céd"] });
  const bytes = utf8(text);
  assert.deepEqual(parse(bytes, { number: () => bytes.fill(0xff).length }), { é: [bytes.length, "a\nb", bytes.length, "céd"] });
  assert.throws(() => parse("[1]", { number: () => { throw new RangeError("mine"); } }), RangeError);
});

test("keeps U+FEFF inside strings", () => {
  for (const text of ['"\ufeffa"', '["é","\ufeff"]', '"\\ufeff"', '"\\ufeff\\n"']) {
    assert.deepEqual(parse(text), JSON.parse(text));
    assert.deepEqual(parse(utf8(text)), JSON.parse(text));
  }
});

test("rejects other input types", () => {
  for (const input of [undefined, null, 1, {}, [91, 93], new ArrayBuffer(2), new Uint16Array(2)]) {
    assert.throws(() => parse(input as never), TypeError);
  }
});

function randomValue(depth: number): unknown {
  const kind = random(depth > 0 ? 8 : 5);
  if (kind === 0) return [null, true, false][random(3)];
  if (kind < 3) return (random(1 << 24) - (1 << 23)) * 10 ** (random(60) - 30);
  if (kind < 5) return Array.from({ length: random(6) }, () => ["a", '"', "\\", "/", "\n", "\0", "é", "€", "😀", "\ufeff", "\u2028"][random(11)]).join("");
  if (kind < 7) return Array.from({ length: random(5) }, () => randomValue(depth - 1));
  return Object.fromEntries(Array.from({ length: random(5) }, (_, i) => [`${i}${randomValue(0)}`, randomValue(depth - 1)]));
}

// JSON.parse accepts more: duplicate keys and unpaired surrogate escapes.
test("matches JSON.parse on random documents and damaged ones", () => {
  const damage = '[]{}",:\\0-.eu \né';
  let accepted = 0;
  for (let i = 0; i < 20000; i++) {
    const text = JSON.stringify(randomValue(4), null, random(3));
    assert.deepEqual(parse(text), JSON.parse(text));
    assert.deepEqual(parse(utf8(text)), JSON.parse(text));
    const at = random(text.length + 1);
    const broken = (text.slice(0, at) + damage[random(damage.length)] + text.slice(at + random(2))).toWellFormed();
    let want: unknown;
    let valid = true;
    try { want = JSON.parse(broken); } catch { valid = false; }
    try {
      const got = parse(broken);
      assert.ok(valid, broken);
      assert.deepEqual(got, want);
      accepted++;
    } catch (error) {
      if (!(error instanceof VJsonError)) throw error;
      if (valid) assert.match(error.message, /Duplicate|Invalid|range/, broken);
      if (valid && /Invalid/.test(error.message)) assert.match(broken, /\\u[dD]/, broken);
    }
  }
  assert.ok(accepted > 1000);
});

// The same documents every time. make fuzz-ts goes on from other seeds.
test("fuzzer finds nothing in its first documents", async () => {
  assert.equal(await run(1, 3000), undefined);
});

test("deep nesting", () => {
  const depth = 1_000_000;
  let value = parse("[".repeat(depth) + "]".repeat(depth)) as unknown[];
  let levels = 1;
  for (; value.length === 1; levels++) value = value[0] as unknown[];
  assert.equal(levels, depth);
  // Deeply nested and malformed: what corrupted memory in CVE-2026-143945.
  for (const open of ["[", '{"a":', '[0,{"a":0,"b":']) {
    for (const tail of ["", "]", "}", ",", ":", "x", '"', "1]}", '{"a"', '"\\ud800"']) {
      for (const levels of [1, 15, 16, 17, 100, 5000]) failure(open.repeat(levels) + tail + (tail === "]" && open === "[" && levels === 1 ? "]" : ""));
    }
  }
});

test("takes linear time on many strings before one escape", () => {
  // Searching from every string to the end of the input would take minutes here.
  const text = `[${'"a",'.repeat(1_000_000)}"\\n"]`;
  assert.equal((parse(text) as unknown[]).length, 1_000_001);
  assert.equal((parse(text.replace('"a"', '"é"')) as unknown[]).length, 1_000_001);
  // Nor may it search again after there was none.
  const { indexOf } = Uint8Array.prototype;
  let calls = 0;
  Uint8Array.prototype.indexOf = function (...args) { calls++; return indexOf.apply(this, args); };
  try {
    parse('["a","b","c","d","e"]');
  } finally {
    Uint8Array.prototype.indexOf = indexOf;
  }
  assert.equal(calls, 1);
});

test("recovers after a large document", () => {
  const big = JSON.stringify("€".repeat(20_000_000));
  assert.equal((parse(big) as string).length, 20_000_000);
  assert.deepEqual(parse("[1]"), [1]);
});

test("gives memory back after a large document, valid or not", () => {
  parse("[1]");
  const { Instance } = WebAssembly;
  let made = 0;
  WebAssembly.Instance = new Proxy(Instance, { construct: (target, args) => (made++, Reflect.construct(target, args)) });
  try {
    const big = " ".repeat(30_000_000);
    parse(`${big}1`);
    parse("[1]");
    failure(big);
    parse("[1]");
    assert.equal(made, 2);
    // The callback's own large document leaves a new instance to decode the escapes with.
    const escapes = "\\n".repeat(50_000);
    assert.deepEqual(parse(`[1,"${escapes}"]`, { number: () => parse(`${big}2`) }), [2, "\n".repeat(50_000)]);
  } finally {
    WebAssembly.Instance = Instance;
  }
});

setFlagsFromString("--expose-gc");
const gc = runInNewContext("gc") as () => void;
function heapUsed(): number {
  gc();
  gc(); // what only weak references held
  return process.memoryUsage().heapUsed;
}

/** Bytes that stay in use for each copy of `item` in an array. */
function held(item: string): number {
  const text = `[${Array(5000).fill(item).join()}]`;
  const measure = () => {
    const before = heapUsed();
    const values = parse(text) as unknown[];
    const used = heapUsed() - before;
    assert.deepEqual(values[4999], JSON.parse(item));
    return used / values.length;
  };
  measure();
  return measure();
}

test("values take about as much memory as those of JSON.parse", () => {
  // Engines make room for more elements than an array has if it grows, and for all
  // smaller names if a name is an array index. Without care, these took up to fifty
  // times as much.
  const names = Array.from({ length: 100 }, (_, i) => `"${i}":0`).join();
  for (const [item, limit] of [["[0]", 130], ["[[[[]]]]", 400], ["[1,2,3,4,5]", 150], [`{${names}}`, 3000]] as const) {
    const used = held(item);
    assert.ok(used < limit, `${used} bytes for ${item}`);
  }
  for (const name of ["9", "10", "99", "999", "1000", "9999", "10000", "4294967294"]) {
    const used = held(`{"${name}":[]}`);
    assert.ok(used < 1000, `${used} bytes for an object with the name ${name}`);
  }
});

test("a value that is kept does not keep the document", () => {
  const kept: unknown[] = [];
  const before = heapUsed();
  for (let i = 0; i < 100; i++) {
    const text = `{"name":"${"n".repeat(20)}${i}","number":${"1".repeat(20)}${i},"rest":"${"x".repeat(1_000_000)}"}`;
    const { name } = parse(text, { number: (n) => kept.push(n) }) as { name: string };
    kept.push(name);
  }
  assert.ok(heapUsed() - before < 20_000_000);
  assert.equal(kept.length, 200);
});
