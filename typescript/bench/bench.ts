// Throughput against JSON.parse. Reports input MB/s, best of five.
import { parse } from "../src/index.ts";

const repeat = (item: string, size: number) => `[${Array(Math.ceil(size / item.length)).fill(item).join(",")}]`;
const documents = {
  records: '{"id":"txn_8f2kq","amount":-12.50,"pending":false,"category":["food","coffee"],"note":null}',
  prose: '"The quick brown fox jumps over the lazy dog, again and again and again."',
  numbers: "3.14159265,-271828,1e-9,42",
  multilingual: '"日本語 Привет 😀"',
  escapes: '"line one\\nline \\u00e9"',
};

function best(f: (text: string) => unknown, text: string): number {
  const reps = Math.max(1, Math.ceil(2e7 / text.length));
  let fastest = Infinity;
  for (let trial = 0; trial < 5; trial++) {
    const start = performance.now();
    for (let i = 0; i < reps; i++) f(text);
    fastest = Math.min(fastest, performance.now() - start);
  }
  return (new TextEncoder().encode(text).length * reps) / fastest / 1000;
}

console.log("document          bytes  verified-json  JSON.parse");
for (const [name, item] of Object.entries(documents)) {
  for (const size of [200, 100_000]) {
    const text = repeat(item, size);
    console.log(name.padEnd(14), String(text.length).padStart(8), best(parse, text).toFixed(0).padStart(8), best(JSON.parse, text).toFixed(0).padStart(11));
  }
}
