// Checks the Lean WebAssembly model against this engine. See tests/model.c.
import { readFileSync } from "node:fs";

const dir = process.argv[2];
const LOCALS = 20, SLOTS = 32, WINDOW = 256, BASE = 1024;
const module = new WebAssembly.Module(readFileSync(`${dir}/wasm_cases.wasm`));
const exports = new WebAssembly.Instance(module).exports;
const labels = readFileSync(`${dir}/wasm.txt`, "utf8").split("\n");
const file = readFileSync(`${dir}/wasm.vec`);
const view = new DataView(file.buffer, file.byteOffset, file.byteLength);
const memory = new Uint8Array(exports.memory.buffer);
const outside = memory.slice();

const count = view.getUint32(4, true);
const record = 8 + 16 * SLOTS + 2 * WINDOW;
let failures = 0;
for (let n = 0; n < count && failures < 10; n++) {
  const at = 8 + n * record;
  const which = view.getUint32(at, true);
  const taken = view.getUint32(at + 4, true);
  const slot = (start, i) => view.getUint32(start + 8 * i, true);
  const before = Array.from({ length: LOCALS }, (_, i) => slot(at + 8, i) | 0);
  const memBefore = file.subarray(at + 8 + 16 * SLOTS, at + 8 + 16 * SLOTS + WINDOW);
  const memAfter = file.subarray(at + 8 + 16 * SLOTS + WINDOW, at + record);
  const fail = (what) => { failures++; console.error(`${labels[which]}\n  ${what}`); };
  for (let l = 0; l < LOCALS; l++) {
    memory.set(memBefore, BASE);
    const got = exports[`c${which}_${l}`](...before) >>> 0;
    const want = slot(at + 8 + 8 * SLOTS, l);
    if (got !== want) fail(`local ${l}: model ${want}, engine ${got}`);
  }
  if (Buffer.compare(memory.subarray(BASE, BASE + WINDOW), memAfter)) fail("memory differs");
  outside.set(memAfter, BASE);
  if (Buffer.compare(memory, outside)) fail("wrote outside the window");
  if (labels[which].startsWith("cond ") && exports[`c${which}_taken`](...before) !== taken) fail(`model ${taken}`);
}
if (failures) { console.error("the model is wrong"); process.exit(1); }
console.log(`model agrees with the engine on ${count} vectors`);
