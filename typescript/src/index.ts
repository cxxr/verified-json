/**
 * Strict RFC 8259 JSON with a parser verified in Lean.
 *
 * The proofs cover the WebAssembly code that validates the input and records
 * where each value is, up to a model of its instructions. This wrapper (trusted, not proven) builds JavaScript
 * values from that record, and only after the whole input has been accepted.
 */

import { wasm } from "./wasm.ts";

export type JsonValue = null | boolean | number | string | JsonValue[] | { [key: string]: JsonValue };

export interface ParseOptions {
  /**
   * Converts the exact text of each number. Use this for `BigInt` or decimal
   * types. Without it, numbers are rounded to doubles, and ones too large for a
   * double are errors.
   */
  number?: (text: string) => unknown;
  /** The most bytes of UTF-8 that the input may have. Never more than 2,147,483,646. */
  maxInputBytes?: number;
  /**
   * The most bytes of UTF-8 that an object key may have, after its escapes are
   * decoded. No limit by default. V8 can be very slow with keys of more than
   * 16,383 characters.
   */
  maxKeyBytes?: number;
  /** The same for all keys of the document together. */
  maxTotalKeyBytes?: number;
}

/** Thrown when the input is not strict JSON, or when its keys exceed a limit that you set. */
export class JsonError extends SyntaxError {
  /** Where the problem is: a string index for string input, a byte offset for bytes. */
  readonly offset: number;
  override readonly name = "JsonError";

  constructor(message: string, offset: number) {
    super(`${message} at ${offset}`);
    this.offset = offset;
  }
}

interface Exports {
  memory: WebAssembly.Memory;
  parse(tape: number, src: number, n: number, capacity: number): number;
  parse_strict(tape: number, src: number, n: number, capacity: number): number;
  unescape(dst: number, src: number, n: number): number;
}

/** The module keeps its lookup tables below this address. `lean/Emit.lean` checks that they fit. */
const HEAP = 8192;
const PAGE = 65536;
const LITTLE_ENDIAN = new Uint8Array(new Uint32Array([1]).buffer)[0] === 1;
const MAX_INPUT = 0x7ffffffe;
/**
 * V8 gives an object with a name such as "999" room for all smaller ones too, 12 KB
 * for 10 bytes of input. A name this far out makes it use a table instead.
 */
const FAR = 0xfffffffe;
const INDEX = /^[1-9][0-9]{1,3}$/;
/** Below this length, converting single characters is faster than calling the decoder. */
const SHORT = 16;
/** WebAssembly memory cannot shrink, so an instance that grew past this is dropped. */
const KEEP = 1 << 26;

// Read these through the engine's own getters. An object that lies about its
// length or type could otherwise place the tape over the lookup tables.
const TypedArray = Object.getPrototypeOf(Uint8Array.prototype) as object;
const getter = (name: PropertyKey) => Object.getOwnPropertyDescriptor(TypedArray, name)!.get!;
const lengthOf = getter("length");
const tagOf = getter(Symbol.toStringTag);

const encoder = new TextEncoder();
// Without ignoreBOM the decoder would drop U+FEFF from the start of strings.
const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
/** For error positions, which may cut a character in two. */
const lenient = new TextDecoder("utf-8", { ignoreBOM: true });

let module: WebAssembly.Module | undefined;
let instance: Exports | undefined;

function load(): Exports {
  module ??= new WebAssembly.Module(Uint8Array.from(atob(wasm), (c) => c.charCodeAt(0)));
  instance ??= new WebAssembly.Instance(module).exports as unknown as Exports;
  return instance;
}

/** Make the first `size` bytes of memory usable and return a view of all of it. */
function reserve(memory: WebAssembly.Memory, size: number): Uint8Array {
  const missing = size - memory.buffer.byteLength;
  if (missing > 0) memory.grow(Math.ceil(missing / PAGE));
  return new Uint8Array(memory.buffer);
}

/** Drop an instance whose memory has become large, even if parsing failed. */
function release(): void {
  if (instance !== undefined && instance.memory.buffer.byteLength > KEEP) instance = undefined;
}

/** A validated document, copied out of WebAssembly memory. */
interface Parsed {
  bytes: Uint8Array;
  /** Two words per entry: start and stop. */
  tape: Uint32Array;
}

function limit(name: string, value: number | undefined, fallback: number): number {
  if (value === undefined) return fallback;
  if (value === Infinity || (Number.isSafeInteger(value) && value >= 0)) return value;
  throw new RangeError(`verified-json: ${name} must be a nonnegative safe integer or Infinity`);
}

function run(input: string | Uint8Array, maxInputBytes: number): Parsed {
  // One UTF-16 unit needs at most three UTF-8 bytes. Bound the reservation too.
  const length = typeof input === "string" ? input.length : (lengthOf.call(input) as number);
  if (length > maxInputBytes) throw new RangeError("verified-json: input is too large");
  // The encoder would silently replace an unpaired surrogate with U+FFFD. No document has a byte 0xff, so with that
  // in its place the parser stops there, or at a mistake before it.
  const end = typeof input === "string" && !input.isWellFormed() ? input.search(/\p{Surrogate}/u) : length;
  const { memory, parse, parse_strict } = load();
  const room = typeof input === "string" ? Math.min(3 * length, maxInputBytes) : length;
  let heap = reserve(memory, HEAP + room);
  let n = room;
  if (typeof input === "string") {
    const { read, written } = encoder.encodeInto(input.slice(0, end), heap.subarray(HEAP, HEAP + room));
    if (read !== end || (end < length && written === room)) throw new RangeError("verified-json: input is too large");
    n = written;
    if (end < length) heap[HEAP + n++] = 0xff;
  } else heap.set(input, HEAP);

  // Most documents need far fewer entries than bytes.
  const tape = (HEAP + n + 7) & ~7;
  const at = tape >>> 0;
  let capacity = Math.floor(n / 4) + 64;
  let count = 0;
  for (;;) {
    heap = reserve(memory, at + 8 * capacity);
    count = parse_strict(at, HEAP, n, capacity);
    if (count !== 0) break;
    capacity = n;
  }
  // Copy before building. A number callback may call parse again, and the
  // input itself may change, for example if it is shared with a worker.
  const bytes = heap.slice(HEAP, HEAP + n);
  if (count < 0) {
    const offset = -(count + 1);
    let message = "Invalid JSON";
    if (offset === n) message = "Unexpected end of JSON";
    else if (end < length && offset === n - 1) message = "Unpaired surrogate";
    else if (bytes[offset] === 0x22 && parse(at, HEAP, n, capacity) > 0) message = "Duplicate object key";
    throw new JsonError(message, position(input, bytes, offset));
  }
  // WebAssembly memory is little-endian, whatever the host is.
  const copy = new Uint32Array(memory.buffer, at, 2 * count).slice();
  if (!LITTLE_ENDIAN) {
    const words = new DataView(memory.buffer, at);
    for (let i = 0; i < copy.length; i++) copy[i] = words.getUint32(4 * i, true);
  }
  return { bytes, tape: copy };
}

/** Report positions in a string input as string indices. */
function position(input: string | Uint8Array, bytes: Uint8Array, offset: number): number {
  return typeof input === "string" ? lenient.decode(bytes.subarray(0, offset)).length : offset;
}

/** The result is in WebAssembly memory, so use it before calling anything else here. */
function unescape(bytes: Uint8Array): Uint8Array {
  const { memory, unescape } = load();
  const heap = reserve(memory, HEAP + 2 * bytes.length);
  heap.set(bytes, HEAP);
  const dst = HEAP + bytes.length;
  return heap.subarray(dst, dst + unescape(dst, HEAP, bytes.length));
}

function toDouble(text: string): number {
  return Number(text);
}

/**
 * Parse a JSON document from a string or from UTF-8 bytes.
 *
 * Throws `JsonError` on anything malformed, on duplicate object keys, on numbers
 * too large for a double, and on keys over a limit in `options`. Throws
 * `RangeError` if the input is too large. As with `JSON.parse`, a `"__proto__"`
 * key becomes an ordinary property.
 */
export function parse(input: string | Uint8Array, options?: ParseOptions & { number?: undefined }): JsonValue;
export function parse(input: string | Uint8Array, options: ParseOptions): unknown;
export function parse(input: string | Uint8Array, options?: ParseOptions): unknown {
  if (typeof input !== "string" && tagOf.call(input) !== "Uint8Array") {
    throw new TypeError("verified-json: expected a string or a Uint8Array");
  }
  try {
    const maxInput = Math.min(MAX_INPUT, limit("maxInputBytes", options?.maxInputBytes, MAX_INPUT));
    const maxKey = limit("maxKeyBytes", options?.maxKeyBytes, Infinity);
    const total = limit("maxTotalKeyBytes", options?.maxTotalKeyBytes, Infinity);
    const { bytes, tape } = run(input, maxInput);
    return build(input, bytes, tape, options?.number ?? toDouble, maxKey, total);
  } finally {
    release();
  }
}

/** Walk the tape once. Nesting lives in arrays, not on the call stack. */
function build(
  input: string | Uint8Array, bytes: Uint8Array, tape: Uint32Array, number: (text: string) => unknown,
  maxKeyBytes: number, remainingKeyBytes: number,
): unknown {
  const all = typeof input === "string" ? input : decoder.decode(bytes);

  // String index of a byte offset. Tape order is input order, so this cursor
  // and the next one only move forward.
  const ascii = all.length === bytes.length;
  let byte = 0;
  let unit = 0;
  const index = (offset: number): number => {
    if (ascii) return offset;
    for (; byte < offset; byte++) {
      const b = bytes[byte]!;
      if (b < 0x80 || b >= 0xc0) unit += b < 0xf0 ? 1 : 2;
    }
    return unit;
  };
  /**
   * A slice can keep the whole document in memory. So this is only for keys and
   * numbers, which engines copy or convert. Other strings are built from the bytes.
   */
  const text = (start: number, stop: number): string => all.slice(index(start), index(stop));

  let backslash = -1;
  const string = (start: number, stop: number, key: boolean): string => {
    if (backslash < start) {
      backslash = bytes.indexOf(0x5c, start);
      if (backslash === -1) backslash = Infinity;
    }
    const decoded = backslash < stop ? unescape(bytes.subarray(start + 1, stop - 1)) : undefined;
    if (key) {
      // Bound the work before using the name as a JavaScript property, including
      // the membership test in put. Escaped and literal spellings cost the same.
      const length = decoded?.length ?? (stop - start - 2);
      if (length > maxKeyBytes) fail("Object key is too long", start);
      if (length > remainingKeyBytes) fail("Total key size exceeded", start);
      remainingKeyBytes -= length;
      return decoded ? decoder.decode(decoded) : text(start + 1, stop - 1);
    }
    if (decoded) return decoder.decode(decoded);
    if (ascii && stop - start < SHORT) {
      const codes: number[] = [];
      for (let i = start + 1; i < stop - 1; i++) codes.push(bytes[i]!);
      return String.fromCharCode(...codes);
    }
    return decoder.decode(bytes.subarray(start + 1, stop - 1));
  };
  const fail = (message: string, start: number): never => {
    throw new JsonError(message, position(input, bytes, start));
  };

  let root: unknown;
  // Elements wait here until their array closes, which then gets exactly the room it
  // needs. An array that grows keeps room for 17 elements in V8 and up to 25 in
  // JavaScriptCore, about 100 bytes for each byte of "[[[[".
  const values: unknown[] = [];
  let top = 0;
  /** The open object, or where in `values` the elements of the open array start. */
  let box: Record<string, unknown> | number | undefined;
  let key: string | undefined;
  let end = tape.length;
  let began = 0;
  const boxes: (typeof box)[] = [];
  const keys: (typeof key)[] = [];
  const ends: number[] = [];

  const put = (value: unknown): void => {
    if (box === undefined) root = value;
    else if (typeof box === "number") values[top++] = value;
    else if (key! in box) {
      // The name is inherited, since the parser rejects repeated keys. Plain
      // assignment to "__proto__" would replace the prototype, and to others
      // could fail or call a setter.
      Object.defineProperty(box, key!, { __proto__: null, value, writable: true, enumerable: true, configurable: true } as PropertyDescriptor);
    } else box[key!] = value;
  };

  for (let i = 0; ; i += 2) {
    while (box !== undefined && i === end) {
      let value: unknown = box;
      if (typeof box === "number") {
        value = values.slice(box, top);
        top = box;
      }
      box = boxes.pop();
      key = keys.pop();
      end = ends.pop()!;
      began = i; // later than it really began, which only makes the check below stricter
      put(value);
    }
    if (i === tape.length) return root;
    if (typeof box === "object") {
      key = string(tape[i]!, tape[i + 1]!, true);
      // Room for as many names as there were entries so far is no waste.
      if (INDEX.test(key) && Number(key) > i - began && !(FAR in box)) {
        box[FAR] = null;
        delete box[FAR];
      }
      i += 2;
    }
    const start = tape[i]!;
    const stop = tape[i + 1]!;
    switch (bytes[start]) {
      case 0x7b: // {
      case 0x5b: // [
        boxes.push(box);
        keys.push(key);
        ends.push(end);
        box = bytes[start] === 0x7b ? {} : top;
        end = 2 * stop;
        began = i;
        break;
      case 0x22: // "
        put(string(start, stop, false));
        break;
      case 0x74: // t
        put(true);
        break;
      case 0x66: // f
        put(false);
        break;
      case 0x6e: // n
        put(null);
        break;
      default: {
        const value = number(number === toDouble ? text(start, stop) : decoder.decode(bytes.subarray(start, stop)));
        if (number === toDouble && !Number.isFinite(value)) fail("Number is out of range", start);
        put(value);
      }
    }
  }
}
