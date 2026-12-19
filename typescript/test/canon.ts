// Prints what this package makes of each document on standard input, in the
// form python/tests/compare.py describes.
import { readFileSync, writeSync } from "node:fs";
import { parse, VJsonError, type ParseOptions } from "../src/index.ts";

class Exact {
  readonly text: string;
  constructor(text: string) { this.text = text; }
}
/** Punctuation between the values still to be printed. */
class Mark extends Exact {}

const hex = (text: string) => {
  if (!text.isWellFormed()) throw new Error("the parser returned an unpaired surrogate");
  return Buffer.from(text).toString("hex");
};

function canon(input: string | Uint8Array, options?: ParseOptions): string {
  let value: unknown;
  try {
    value = options === undefined ? parse(input) : parse(input, options);
  } catch (error) {
    if (error instanceof VJsonError) return `!${error.offset} ${error.message}`;
    throw error;
  }
  const out: string[] = [];
  const todo = [value];
  while (todo.length > 0) {
    value = todo.pop();
    if (value instanceof Mark) out.push(value.text);
    else if (value instanceof Exact) out.push("#", value.text);
    else if (value === null) out.push("n");
    else if (typeof value === "boolean") out.push(value ? "t" : "f");
    else if (typeof value === "string") out.push('"', hex(value));
    else if (typeof value === "number") {
      const bits = Buffer.alloc(8);
      bits.writeDoubleBE(value);
      out.push("=", bits.toString("hex"));
    } else if (Array.isArray(value)) {
      out.push("[");
      todo.push(new Mark("]"));
      for (let i = value.length - 1; i >= 0; i--) todo.push(new Mark(","), value[i]);
    } else {
      out.push("{");
      todo.push(new Mark("}"));
      const entries = Object.entries(value as object).map(([key, item]) => [hex(key), item] as const);
      entries.sort(([a], [b]) => (a < b ? 1 : -1));
      for (const [key, item] of entries) todo.push(new Mark(","), item, new Mark(`${key}:`));
    }
  }
  return out.join("");
}

const exact = { number: (text: string) => new Exact(text) };
const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const all = readFileSync(0);
for (let at = 0; at < all.length;) {
  const start = at + 4;
  at = start + all.readUInt32LE(at);
  const data = all.subarray(start, at);
  let text: string | undefined;
  try {
    text = decoder.decode(data);
  } catch {}
  const strings = text === undefined ? ["-", "-"] : [canon(text, exact), canon(text)];
  const line = Buffer.from(`${canon(data, exact)}\t${strings[0]}\t${canon(data)}\t${strings[1]}\n`);
  for (let sent = 0; sent < line.length;) sent += writeSync(1, line, sent);
}
