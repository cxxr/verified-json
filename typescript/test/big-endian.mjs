// Run by verified-json.test.ts in its own process. WebAssembly memory is always
// little-endian. This makes Uint32Array read it the way a big-endian host would.
const Real = Uint32Array;
globalThis.Uint32Array = class extends Real {
  constructor(...args) {
    super(...args);
    if (args[0] instanceof ArrayBuffer) {
      const view = new DataView(args[0], args[1] ?? 0);
      return Real.from({ length: args[2] ?? args[0].byteLength / 4 }, (_, i) => view.getUint32(4 * i, false));
    }
    if (Array.isArray(args[0]) && args[0][0] === 1) return new Real([0x01000000]);
  }
};
const { parse } = await import("../src/index.ts");
const text = '{"a":[1,"x\\n",true],"b":{"c":null}}';
if (JSON.stringify(parse(text)) !== JSON.stringify(JSON.parse(text))) {
  console.error(JSON.stringify(parse(text)));
  process.exit(1);
}
