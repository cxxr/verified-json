// Fuzzes the package against JSON.parse. `make fuzz-ts` runs it.
//
// Each document comes from a seed of its own, so `--seed N --count 1` repeats
// one case. It is parsed from a string and from several kinds of byte array,
// with and without a callback.
import { randomInt } from "node:crypto";
import { availableParallelism } from "node:os";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { parse, VJsonError, type ParseOptions } from "../src/index.ts";

/** Repeatable decisions. The generator is mulberry32. */
class Random {
  private state: number;
  constructor(seed: number) {
    this.state = Math.imul(seed ^ Math.floor(seed / 2 ** 32), 0x9e3779b1);
  }
  below(n: number): number {
    this.state = (this.state + 0x6d2b79f5) | 0;
    let x = this.state;
    x = Math.imul(x ^ (x >>> 15), x | 1);
    x ^= x + Math.imul(x ^ (x >>> 7), x | 61);
    return ((x ^ (x >>> 14)) >>> 0) % n;
  }
  chance(percent: number): boolean { return this.below(100) < percent; }
  pick<T>(of: readonly T[]): T { return of[this.below(of.length)]!; }
  many<T>(most: number, make: (i: number) => T): T[] { return Array.from({ length: this.below(most + 1) }, (_, i) => make(i)); }
}

const inherited = [...Object.getOwnPropertyNames(Object.prototype), "length", "then", "toJSON", "prototype"];
const names = [...inherited, "", "a", "b", "aa", "0", "1", "01", "-1", "4294967294", "4294967295", "é", "e\u0301", "€", "😀", "\n", "\0", '"', "\\", "/",
  "\ufeff", "\u2028", "\uffff"];
const characters = [..."az09 \"\\/\0\x1f\b\f\n\r\t\x7f\x80éÿ߿ࠀ€\ud7ff\ue000\ufeff\ufffd\uffff😀\u{10000}\u{10ffff}\u2028"];
const short: Record<string, string> = { '"': '\\"', "\\": "\\\\", "/": "\\/", "\b": "\\b", "\f": "\\f", "\n": "\\n", "\r": "\\r", "\t": "\\t" };
const numbers = ["0", "-0", "-0.0", "0e0", "-0E-0", "1", "-1", "0.1", "1e5", "1E+0005", "1.50e-3", "9007199254740993", "-9223372036854775809",
  "1.7976931348623158e308", "1e-999", "5e-324", "2.4703282292062327e-324", "2.4703282292062328e-324", "2.2250738585072011e-308",
  "0.1000000000000000055511151231257827", `1${"0".repeat(308)}`];
const tooLarge = ["1.7976931348623159e308", "1e309", "-1e999", `1${"0".repeat(309)}`];
const layers = [["[", "]"], ['{"a":', "}"], ['[0,{"é":0,"__proto__":', '},""]'], ['[{},[],"\\n",', "]"]] as const;
const damage = ["[", "]", "{", "}", ",", ":", '"', "\\", "0", "-", ".", "e", "+", "x", " ", "\n", "\0", "\x1f", "\x7f", "é", "\ufeff", "\u00a0",
  "\\ud800", "\\udc00", "\\ud83d\\u0041", "\\u12", "\\x", "NaN", "Infinity", "nul", "True", "//", "'", '":', "01", "1.", "1e999",
  '{"a":1,"\\u0061":2}', '{"k":{"x":1,"x":2},"k":3}'].map((s) => Buffer.from(s))
  .concat([[0x80], [0xc3], [0xe2, 0x82], [0xed, 0xa0, 0x80], [0xf4, 0x90, 0x80, 0x80], [0xc0, 0xaf], [0xf0, 0x9f, 0x98], [0xff]].map((b) => Buffer.from(b)));

/** The random document for a seed. Half of them are damaged. */
export function generate(seed: number): Buffer {
  const random = new Random(seed);
  // How a document spells things is the same throughout, so that some are plain and some are not.
  const escapes = random.pick([0, 0, 10, 50, 100]);
  const spaces = random.pick([0, 0, 0, 10, 50]);
  const repeats = random.pick([0, 0, 2, 20]);
  const large = random.pick([0, 0, 0, 0, 2, 30]);
  let left = random.pick([3, 10, 40, 200]);

  const space = () => (random.chance(spaces) ? random.pick([" ", "\n", "\t", "\r\n", "   "]) : "");
  const spell = (text: string | string[]) => {
    let out = "";
    for (const c of text) {
      if (c >= " " && c !== '"' && c !== "\\" && !random.chance(escapes)) out += c;
      else if (short[c] !== undefined && random.chance(70)) out += short[c];
      else {
        for (let i = 0; i < c.length; i++) {
          const code = c.charCodeAt(i).toString(16).padStart(4, "0");
          out += `\\u${random.chance(50) ? code : code.toUpperCase()}`;
        }
      }
    }
    return `"${out}"`;
  };
  const string = () => spell(random.chance(30) ? "x".repeat(random.below(40)) : random.many(random.pick([1, 3, 8, 30]), () => random.pick(characters)));
  const digits = () => random.many(random.pick([1, 3, 17, 25]), () => random.below(10)).join("");
  const number = () => {
    if (random.chance(large)) return random.pick(tooLarge);
    if (random.chance(40)) return random.pick(numbers);
    return random.pick(["", "-"]) + random.pick(["0", `${1 + random.below(9)}${digits()}`]) + (random.chance(40) ? `.${digits()}5` : "") +
      (random.chance(30) ? random.pick(["e", "E"]) + random.pick(["", "+", "-"]) + random.below(random.pick([10, 250])) : "");
  };
  const list = (brackets: string, items: string[]) => brackets[0] + (items.join(",") || space()) + brackets[1];
  const object = (depth: number) => {
    const keys: string[] = [];
    for (let n = random.below(7); n > 0; n--) {
      const key = random.chance(80) ? random.pick(names) : random.pick(characters) + random.pick(characters);
      if (keys.length > 0 && random.chance(repeats)) keys.push(random.pick(keys));
      else if (!keys.includes(key)) keys.push(key);
    }
    return list("{}", keys.map((key) => `${space()}${spell(key)}${space()}:${value(depth - 1)}`));
  };
  const value = (depth: number): string => {
    left--;
    const kind = depth > 0 && left > 0 ? 4 + random.below(10) : random.below(7);
    const text = kind < 3 ? number() : kind < 5 ? string() : kind < 7 ? random.pick(["null", "true", "false", "[]", "{}"])
      : kind < 10 ? list("[]", random.many(5, () => value(depth - 1))) : object(depth);
    return space() + text + space();
  };
  /** The same thing many times over: deep, wide, long, or with more tape entries than the first tape holds. */
  const big = () => {
    const n = random.pick([20, 100, 300, 1000, 5000, 20000]);
    switch (random.below(6)) {
      case 0: {
        const [open, close] = random.pick(layers);
        const [open2, close2] = random.pick(layers);
        return (open + open2).repeat(n / 4) + value(2) + (close2 + close).repeat(n / 4);
      }
      case 1: return list("[]", [...Array<string>(n).fill(random.pick(["1", "[]", '""', "{}", "[[0]]"])), value(3)]);
      case 2: {
        const members = Array.from({ length: n }, (_, i) => `${spell(`${i}`)}:${i}`);
        return list("{}", [...members, `${spell(random.pick(["x", "7", "__proto__"]))}:${value(3)}`]);
      }
      case 3: return spell(Array.from({ length: 20 }, () => random.pick(characters)).join("").repeat(n / 20));
      case 4: return list("[]", Array.from({ length: Math.min(n, 1000) }, () => value(2)));
      default: return list("[]", [`"${"x".repeat(4 * n)}"`, spell("é"), value(3)]);
    }
  };

  let data = Buffer.from(random.chance(2) ? big() : value(1 + random.below(6)));
  if (random.chance(50)) return data;
  for (let n = random.pick([1, 1, 1, 2, 4]); n > 0; n--) {
    const at = random.below(data.length + 1);
    const end = at + random.pick([1, 1, 2, 8, 100]);
    const before = data.subarray(0, at);
    switch (random.below(6)) {
      case 0: data = Buffer.concat([before, random.pick(damage), data.subarray(at)]); break;
      case 1: case 2: data = Buffer.concat([before, random.pick(damage), data.subarray(at + 1)]); break;
      case 3: data = Buffer.concat([before, data.subarray(end)]); break;
      case 4: data = Buffer.concat([data.subarray(0, end), data.subarray(at)]); break;
      case 5: data = before;
    }
  }
  return data;
}

const strict = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
/** Text whose surrogate escapes all come in pairs, up to a last one that may be unfinished. */
const paired = /^(?:[^\\]|\\[^u]|\\u[^dD]|\\u[dD][0-7]|\\u[dD][89abAB][0-9a-fA-F]{2}\\u[dD][c-fC-F])*(?:\\(?:u(?:[dD](?:[89abAB](?:[0-9a-fA-F](?:[0-9a-fA-F](?:\\(?:u[dD]?)?)?)?)?)?)?)?)?$/;

function decode(bytes: Uint8Array): string | undefined {
  try {
    return strict.decode(bytes);
  } catch {
    return undefined;
  }
}

/**
 * Could these bytes be the start of a document? V8 tells the end of the input
 * from a wrong character, but lets unpaired surrogate escapes by.
 */
function viable(bytes: Uint8Array): boolean {
  let text: string;
  try {
    // With stream, an unfinished character at the end is no error. It can only be right where any other would be.
    const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
    text = decoder.decode(bytes, { stream: true });
    if (Buffer.byteLength(text) < bytes.length) text += "\ufffd";
  } catch {
    return false;
  }
  try {
    JSON.parse(text);
  } catch (error) {
    const { message } = error as Error;
    if (!message.startsWith("Unexpected end") && Number(/at position (\d+)/.exec(message)?.[1]) !== text.length) return false;
  }
  return !text.includes("\\u") || paired.test(text);
}

const tokens = /"(?:[^"\\]|\\.)*"|[{}[\]:]|-?\d[-+.\deE]*/gs;

/** Where a valid document has its first repeated key, in the first object that has one, or else its first number too large for a double. */
function firstFault(text: string, exact: boolean): { message: string; at: number } | undefined {
  const all = [...text.matchAll(tokens)];
  const objects: { keys: Set<string>; at: number }[] = [];
  const stack: typeof objects = [];
  let large = -1;
  for (const [i, { 0: token, index }] of all.entries()) {
    if (token === "{" || token === "[") {
      stack.push({ keys: new Set(), at: -1 });
      objects.push(stack.at(-1)!);
    } else if (token === "}" || token === "]") stack.pop();
    else if (token[0] === '"') {
      if (all[i + 1]?.[0] !== ":") continue;
      const object = stack.at(-1)!;
      const key = JSON.parse(token);
      if (object.keys.has(key) && object.at < 0) object.at = index;
      object.keys.add(key);
    } else if (large < 0 && token !== ":" && !Number.isFinite(Number(token))) large = index;
  }
  const repeat = objects.find(({ at }) => at >= 0);
  if (repeat !== undefined) return { message: "Duplicate object key", at: repeat.at };
  return large < 0 || exact ? undefined : { message: "Number is out of range", at: large };
}

function fail(message: string): never { throw new Error(message); }
const show = (value: unknown) =>
  (typeof value === "object" && value !== null ? `an object with ${JSON.stringify(Object.keys(value))}` : String(JSON.stringify(value))).slice(0, 300);

/** Equal down to prototypes, order of keys, kind of property and sign of zero. Does not recurse. */
function same(got: unknown, want: unknown): void {
  const todo: [unknown, unknown][] = [[got, want]];
  while (todo.length > 0) {
    const [a, b] = todo.pop()!;
    if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) {
      if (!Object.is(a, b)) fail(`${show(a)} is not ${show(b)}`);
      continue;
    }
    if (Object.getPrototypeOf(a) !== Object.getPrototypeOf(b)) fail(`${show(a)} has the wrong prototype, not that of ${show(b)}`);
    const keys = Object.getOwnPropertyNames(b);
    const own = Object.getOwnPropertyNames(a);
    if (own.length !== keys.length || own.some((key, i) => key !== keys[i])) fail(`${show(a)} is not ${show(b)}`);
    for (const key of keys) {
      const [mine, theirs] = [Object.getOwnPropertyDescriptor(a, key)!, Object.getOwnPropertyDescriptor(b, key)!];
      if (mine.writable !== theirs.writable || mine.enumerable !== theirs.enumerable || mine.configurable !== theirs.configurable) {
        fail(`${show(a)} has an unusual property ${key}`);
      }
      todo.push([mine.value, theirs.value]);
    }
  }
}

type Result = { value: unknown } | { message: string; at: number };
function attempt(input: string | Uint8Array, options?: ParseOptions): Result {
  try {
    return { value: options === undefined ? parse(input) : parse(input, options) };
  } catch (error) {
    if (!(error instanceof VJsonError)) throw error;
    const [, message, at] = /^(.*) at (\d+)$/s.exec(error.message) ?? fail(`odd message ${error.message}`);
    if (Number(at) !== error.offset) fail(`${error.message}, but its offset is ${error.offset}`);
    return { message: message!, at: error.offset };
  }
}

function sameResult(got: Result, want: Result, how: string): void {
  if ("value" in got && "value" in want) {
    try {
      same(got.value, want.value);
    } catch (error) {
      fail(`${how}: ${(error as Error).message}`);
    }
  } else if ("value" in got || "value" in want || got.message !== want.message || got.at !== want.at) {
    fail(`${how}: got ${"value" in got ? "a value" : JSON.stringify(got)}, not ${"value" in want ? "a value" : JSON.stringify(want)}`);
  }
}

/** Numbers become strings, so that JSON.parse can be asked about their text as well. */
const exactly: ParseOptions = { number: (text) => `\x01${text}` };
const quoted = (text: string) => text.replace(tokens, (token) => (/^[-\d]/.test(token) ? `"\\u0001${token}"` : token));

/** What JSON.parse makes of these bytes, corrected for what it lets by, or undefined if they are malformed. */
function oracle(data: Uint8Array, exact: boolean): Result | undefined {
  const text = decode(data);
  if (text === undefined || !viable(data)) return undefined;
  let value: unknown;
  try {
    value = JSON.parse(text);
  } catch {
    return undefined;
  }
  const fault = firstFault(text, exact);
  if (fault !== undefined) return { ...fault, at: Buffer.byteLength(text.slice(0, fault.at)) };
  return { value: exact ? JSON.parse(quoted(text)) : value };
}

/** Throws if the package does anything wrong with this input. */
function check(data: Uint8Array): void {
  const got = attempt(data);
  const exact = attempt(data, exactly);
  const want = oracle(data, false);
  if (want !== undefined) {
    sameResult(got, want, "from bytes");
    sameResult(exact, oracle(data, true)!, "with a callback");
  } else {
    if ("value" in got) fail("accepted a malformed document");
    sameResult(exact, got, "with a callback");
    const { message, at } = got;
    const right = at === data.length ? "Unexpected end of JSON" : "Invalid JSON";
    if (message !== right || !viable(data.subarray(0, at)) || (at < data.length && viable(data.subarray(0, at + 1)))) {
      fail(`"${message} at ${at}" is not where the input stops being the start of a document`);
    }
  }

  const shared = new Uint8Array(new SharedArrayBuffer(data.length + 3), 3);
  shared.set(data);
  sameResult(attempt(shared), got, "from shared memory");
  const text = decode(data);
  if (text !== undefined) {
    // Positions in a string count UTF-16 units.
    const inUnits = (result: Result): Result => ("value" in result ? result : { ...result, at: decode(data.subarray(0, result.at))?.length ?? -1 });
    sameResult(attempt(text), inUnits(got), "from a string");
    sameResult(attempt(text, exactly), inUnits(exact), "from a string with a callback");
    for (const at of [0, text.length >> 1, text.length]) {
      const broken = `${text.slice(0, at)}\ud800${text.slice(at)}`;
      const repaired = broken.toWellFormed();
      let first = 0;
      while (broken[first] === repaired[first]) first++;
      const all = inUnits(got);
      const earlier = "message" in all && all.message === "Invalid JSON" && all.at < first;
      sameResult(attempt(broken), earlier ? all : { message: "Unpaired surrogate", at: first }, "with an unpaired surrogate");
    }
  }

  // A callback may parse something else, overwrite the input, or throw.
  const copy = Uint8Array.from(data);
  let calls = 0;
  const meddle = (number: string) => {
    calls++;
    copy.fill(0xff);
    same(parse(`{"a":["\\n",${calls}]}`), { a: ["\n", calls] });
    return `\x01${number}`;
  };
  sameResult(attempt(copy, { number: meddle }), exact, "with a callback that changes the input");
  if (calls > 0) {
    let left = 1 + (calls >> 1);
    const stop = new Error("stop");
    try {
      parse(data, { number: () => { if (--left === 0) throw stop; } });
    } catch (error) {
      if (error !== stop) throw error;
      return;
    }
    fail("ignored an exception from a callback");
  }
}

function problem(data: Uint8Array): string | undefined {
  try {
    check(data);
    return undefined;
  } catch (error) {
    return String(error).slice(0, 2000);
  }
}

/** Cut pieces out of data until nothing more can go. */
async function minimize(data: Buffer, fails: (data: Buffer) => boolean | Promise<boolean>, tries = 20000): Promise<Buffer> {
  for (let before = -1; before !== data.length && tries > 0;) {
    before = data.length;
    for (let size = Math.max(1, data.length >> 1); size > 0; size = size > 8 ? Math.max(8, size >> 1) : size - 1) {
      const step = data.length > 1000 ? size : 1;
      for (let at = 0; at < data.length && tries > 0; tries--) {
        const less = Buffer.concat([data.subarray(0, at), data.subarray(at + size)]);
        if (await fails(less)) data = less;
        else at += step;
      }
    }
  }
  return data;
}

const report = (seed: number, found: string, data: Buffer, first = seed) =>
  `\nseed ${seed}: ${found}\n` +
  `  smallest input: ${JSON.stringify(data.toString("latin1").slice(0, 1000))} (${data.length} bytes, one character for each)\n` +
  `  repeat with: make fuzz-ts FUZZ_ARGS='--seed ${first} --count ${seed - first + 1}'`;

/**
 * Check documents until one of the limits, and describe the first failure.
 * progress tells another thread how many are done, and that this one is alive.
 */
export async function run(seed: number, count: number, seconds = Infinity, progress = new Uint32Array(2)): Promise<string | undefined> {
  const end = performance.now() + 1000 * seconds;
  const examine = (data: Buffer) => {
    progress[1]!++;
    return problem(data);
  };
  for (let i = 0; i < count && performance.now() < end; progress[0] = ++i) {
    const data = generate(seed + i);
    const found = examine(data);
    if (found === undefined) continue;
    if (examine(data) === undefined) return report(seed + i, found, data, seed); // It takes the documents before it as well.
    const least = await minimize(data, (less) => examine(less) !== undefined);
    return report(seed + i, problem(least) ?? found, least);
  }
  return undefined;
}

/** Whether a document still fails, for one that a thread did not survive. */
function dies(data: Buffer): Promise<boolean> {
  return new Promise((resolve) => {
    const worker = new Worker(fileURLToPath(import.meta.url), { workerData: { document: data } });
    const end = (died: boolean) => { void worker.terminate(); resolve(died); };
    worker.on("message", (found?: string) => end(found !== undefined)).on("error", () => end(true));
    setTimeout(end, 3000, true).unref();
  });
}

/** Run in worker threads, to notice when one hangs or runs out of memory. */
async function supervise(seed: number, count: number, seconds: number, jobs: number): Promise<void> {
  const stuck = 60_000; // Normal documents take milliseconds.
  const shared = Array.from({ length: jobs }, () => new Uint32Array(new SharedArrayBuffer(8)));
  const work = shared.map((progress, i) => new Promise<void>((resolve, reject) => {
    const first = seed + i * 2 ** 32;
    const lost = async (why: string) => {
      clearInterval(watch);
      void worker.terminate();
      const last = first + progress[0]!;
      const data = generate(last);
      const alone = await dies(data);
      reject(report(last, why, alone ? await minimize(data, dies, 200) : data, alone ? last : first));
    };
    const worker = new Worker(fileURLToPath(import.meta.url), { workerData: { fuzz: [first, count, seconds, progress] } });
    worker.on("message", (found?: string) => {
      clearInterval(watch);
      if (found === undefined) resolve();
      else reject(found);
    });
    worker.on("error", (error) => void lost(String(error)));
    let beats = -1;
    const watch = setInterval(() => {
      if (progress[1] === beats) void lost("no answer");
      beats = progress[1]!;
    }, stuck).unref();
  }));
  const failure = await Promise.all(work).then(() => undefined, (found: string) => found);
  console.log(`${shared.reduce((sum, progress) => sum + progress[0]!, 0)} documents from seed ${seed} in ${jobs} threads`);
  if (failure !== undefined) console.error(failure);
  process.exit(failure === undefined ? 0 : 1);
}

if (!isMainThread && workerData?.document !== undefined) {
  parentPort!.postMessage(problem(Buffer.from(workerData.document)));
} else if (!isMainThread && workerData?.fuzz !== undefined) {
  parentPort!.postMessage(await run(...(workerData.fuzz as Parameters<typeof run>)));
} else if (isMainThread && process.argv[1] === fileURLToPath(import.meta.url)) {
  const { seed, count, seconds, jobs } = parseArgs({
    options: { seed: { type: "string" }, count: { type: "string" }, seconds: { type: "string", default: "60" }, jobs: { type: "string" } },
  }).values;
  await supervise(Number(seed ?? randomInt(2 ** 32)), Number(count ?? Infinity), count === undefined ? Number(seconds) : Infinity,
    count === undefined ? Number(jobs ?? availableParallelism()) : 1);
}
