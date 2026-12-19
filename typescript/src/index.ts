/**
 * Strict RFC 8259 JSON with a parser verified in Lean.
 *
 * The proofs cover the WebAssembly code that validates the input and records
 * where each value is. This wrapper (trusted, not proven) builds JavaScript
 * values from that record, and only after the whole input has been accepted.
 */

import { wasm } from "./wasm.ts";

export type JsonValue = null | boolean | number | string | JsonValue[] | { [key: string]: JsonValue };

export interface ParseOptions {
  /**
   * Converts the exact text of each number. The default is `Number`, which
   * rounds to a double. Use this for `BigInt` or decimal types.
   */
  number?: (text: string) => unknown;
}

/** Thrown when the input is not strict JSON. */
export class VJsonError extends SyntaxError {
  /** Where the problem is: a string index for string input, a byte offset for bytes. */
  readonly offset: number;

  constructor(message: string, offset: number) {
    super(`${message} at ${offset}`);
    this.name = "VJsonError";
    this.offset = offset;
  }
}

interface Exports {
  memory: WebAssembly.Memory;
  parse(tape: number, src: number, n: number, capacity: number): number;
  unescape(dst: number, src: number, n: number): number;
}

/** The module keeps its lookup tables below this address. */
const HEAP = 4096;
const PAGE = 65536;
const MAX_INPUT = 0x7ffffffe;
/** WebAssembly memory cannot shrink, so an instance that grew past this is dropped. */
const KEEP = 1 << 26;

const encoder = new TextEncoder();
// Without ignoreBOM the decoder would drop U+FEFF from the start of strings.
const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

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

/** A validated document, copied out of WebAssembly memory. */
interface Parsed {
  bytes: Uint8Array;
  /** Two words per entry: start and stop. */
  tape: Uint32Array;
}

function run(input: string | Uint8Array): Parsed {
  const { memory, parse } = load();
  // One UTF-16 unit is at most three UTF-8 bytes.
  const room = typeof input === "string" ? 3 * input.length : input.length;
  let heap = reserve(memory, HEAP + room);
  let n = room;
  if (typeof input === "string") n = encoder.encodeInto(input, heap.subarray(HEAP)).written;
  else heap.set(input, HEAP);
  if (n > MAX_INPUT) throw new RangeError("vjson: input is too large");

  // Most documents need far fewer entries than bytes.
  const tape = (HEAP + n + 7) & ~7;
  const at = tape >>> 0;
  let capacity = Math.floor(n / 4) + 16;
  let count = 0;
  for (;;) {
    heap = reserve(memory, at + 8 * capacity);
    count = parse(at, HEAP, n, capacity);
    if (count !== 0) break;
    capacity = n;
  }
  // Copy before building. A number callback may call parse again, and the
  // input itself may change, for example if it is shared with a worker.
  const bytes = heap.slice(HEAP, HEAP + n);
  if (heap.length > KEEP) instance = undefined;
  if (count < 0) {
    const offset = -(count + 1);
    const message = offset === n ? "Unexpected end of JSON" : "Invalid JSON";
    throw new VJsonError(message, position(input, bytes, offset));
  }
  return { bytes, tape: new Uint32Array(memory.buffer.slice(at, at + 8 * count)) };
}

/** Report positions in a string input as string indices. */
function position(input: string | Uint8Array, bytes: Uint8Array, offset: number): number {
  return typeof input === "string" ? decoder.decode(bytes.subarray(0, offset)).length : offset;
}

function unescape(bytes: Uint8Array): Uint8Array {
  const { memory, unescape } = load();
  const heap = reserve(memory, HEAP + 2 * bytes.length);
  heap.set(bytes, HEAP);
  const dst = HEAP + bytes.length;
  return heap.slice(dst, dst + unescape(dst, HEAP, bytes.length));
}

function toDouble(text: string): number {
  return Number(text);
}

/**
 * Parse a JSON document from a string or from UTF-8 bytes.
 *
 * Throws `VJsonError` on anything malformed, on duplicate object keys, and on
 * numbers too large for a double. As with `JSON.parse`, a `"__proto__"` key
 * becomes an ordinary property.
 */
export function parse(input: string | Uint8Array): JsonValue;
export function parse(input: string | Uint8Array, options: ParseOptions): unknown;
export function parse(input: string | Uint8Array, options: ParseOptions = {}): unknown {
  if (typeof input === "string") {
    // The encoder would silently replace these with U+FFFD.
    if (!input.isWellFormed()) throw new VJsonError("Unpaired surrogate", input.search(/\p{Surrogate}/u));
  } else if (Object.prototype.toString.call(input) !== "[object Uint8Array]") {
    throw new TypeError("vjson: expected a string or a Uint8Array");
  }
  const { bytes, tape } = run(input);
  return build(input, bytes, tape, options.number ?? toDouble);
}

/** Walk the tape once. Nesting lives in arrays, not on the call stack. */
function build(input: string | Uint8Array, bytes: Uint8Array, tape: Uint32Array, number: (text: string) => unknown): unknown {
  const all = typeof input === "string" ? input : decoder.decode(bytes);

  // String index of a byte offset. Tape order is input order, so this cursor
  // and the next one only move forward and the whole walk stays linear.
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
  const text = (start: number, stop: number): string => all.slice(index(start), index(stop));

  let backslash = -1;
  const string = (start: number, stop: number): string => {
    if (backslash < start) {
      backslash = bytes.indexOf(0x5c, start);
      if (backslash === -1) backslash = Infinity;
    }
    if (backslash >= stop) return text(start + 1, stop - 1);
    return decoder.decode(unescape(bytes.subarray(start + 1, stop - 1)));
  };
  const fail = (message: string, start: number): never => {
    throw new VJsonError(message, position(input, bytes, start));
  };

  let root: unknown;
  let box: unknown[] | Record<string, unknown> | undefined;
  let end = tape.length;
  const boxes: (typeof box)[] = [];
  const ends: number[] = [];

  for (let i = 0; i < tape.length; i += 2) {
    while (i === end) {
      box = boxes.pop();
      end = ends.pop()!;
    }
    let key: string | undefined;
    if (box !== undefined && !Array.isArray(box)) {
      const start = tape[i]!;
      key = string(start, tape[i + 1]!);
      if (Object.hasOwn(box, key)) fail("Duplicate object key", start);
      i += 2;
    }
    const start = tape[i]!;
    const stop = tape[i + 1]!;
    let value: unknown;
    let opened: typeof box;
    switch (bytes[start]) {
      case 0x7b: // {
        value = opened = {};
        break;
      case 0x5b: // [
        value = opened = [];
        break;
      case 0x22: // "
        value = string(start, stop);
        break;
      case 0x74: // t
        value = true;
        break;
      case 0x66: // f
        value = false;
        break;
      case 0x6e: // n
        value = null;
        break;
      default:
        value = number(text(start, stop));
        if (number === toDouble && !Number.isFinite(value)) fail("Number is out of range", start);
    }
    if (box === undefined) root = value;
    else if (Array.isArray(box)) box.push(value);
    else if (key === "__proto__") {
      // Plain assignment would replace the object's prototype.
      Object.defineProperty(box, key, { value, writable: true, enumerable: true, configurable: true });
    } else box[key!] = value;
    if (opened !== undefined) {
      boxes.push(box);
      ends.push(end);
      box = opened;
      end = 2 * stop;
    }
  }
  return root;
}
