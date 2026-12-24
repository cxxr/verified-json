// bench.mjs PARSER time|probe FILE...
import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { basename } from "node:path";
import { isDeepStrictEqual } from "node:util";

const [parser, mode, ...files] = process.argv.slice(2);
const load = createRequire("/work/node/");
const version = (name) => load(`${name}/package.json`).version;
const text = (bytes) => bytes.toString();
const parsers = {
  "JSON.parse": async () => [process.version, text, JSON.parse],
  "verified-json": async () => ["", text, (await import("/repo/typescript/src/index.ts")).parse],
  "secure-json-parse": async () => [version(parser), text, load(parser).parse],
  "json-bigint": async () => [version(parser), text, load(parser).parse],
  "lossless-json": async () => ["4.3.4", text, load(parser).parse],
  json5: async () => [version(parser), text, load(parser).parse],
  "jsonc-parser": async () => [version(parser), text, (input) => {
    const errors = [];
    const value = load(parser).parse(input, errors, { disallowComments: true });
    if (errors.length) throw new SyntaxError("jsonc-parser");
    return value;
  }],
  "rattle-json-parser": async () => ["39b7faf", text, load("/rattle/node/index.js").parse],
};
const [release, convert, parse] = await parsers[parser]();

/** Median time of one call in nanoseconds, over batches of at least 20 ms. */
function time(input) {
  const once = () => { const start = performance.now(); parse(input); return performance.now() - start; };
  for (const start = performance.now(); performance.now() - start < 500;) once();
  const calls = Math.max(1, Math.ceil(20 / Math.min(once(), once(), once())));
  const batches = [];
  for (let i = 0; i < 25; i++) {
    const start = performance.now();
    for (let j = 0; j < calls; j++) parse(input);
    batches.push((performance.now() - start) / calls);
  }
  return batches.sort((a, b) => a - b)[12] * 1e6;
}

for (const file of files) {
  const bytes = readFileSync(file);
  // The only other parser here that takes bytes is verified-json. Strings are what JSON.parse needs.
  const input = mode === "probe" && parser === "verified-json" ? bytes : convert(bytes);
  let result;
  if (mode === "time") {
    if (["JSON.parse", "verified-json", "rattle-json-parser"].includes(parser) && !isDeepStrictEqual(parse(input), JSON.parse(text(bytes)))) throw new Error(`${parser} is wrong about ${file}`);
    result = time(input);
  } else {
    try { parse(input); result = "accepts"; } catch { result = "rejects"; }
  }
  console.log(["node", parser, release, basename(file), bytes.length, result].join("\t"));
}
