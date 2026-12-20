// SPEC: FFI-001, FFI-002, ABI-002. Run both modules in an actual embedder.
const assert = require("node:assert/strict")
const fs = require("node:fs")
for (const path of process.argv.slice(2)) {
    const mod = new WebAssembly.Module(fs.readFileSync(path))
    assert.deepEqual(WebAssembly.Module.imports(mod), [
        {module: "sensor", name: "read", kind: "function"}
    ])
    const functions = WebAssembly.Module.exports(mod).filter(x => x.kind === "function")
    assert.deepEqual(functions.map(x => x.name).sort(), ["bounded", "next"])
    assert.throws(() => new WebAssembly.Instance(mod, {sensor: {}}), WebAssembly.LinkError)
    let calls = 0
    const {bounded, next} = new WebAssembly.Instance(mod, {sensor: {read(key) {
        ++calls
        if (key === 4) throw new RangeError()
        return [-2147483648, 41, 101, 2147483647][key]
    }}}).exports
    assert.deepEqual([0, 1, 2, 3].map(bounded), [0, 41, 100, 100])
    assert.throws(() => bounded(4), RangeError)
    assert.equal(calls, 5)
    // The host exception must propagate without a retry. The instance
    // must accept the next independent call.
    assert.equal(bounded(1), 41)
    assert.equal(calls, 6)
    assert.equal(next(-1), 0)
    assert.equal(next(0), 1)
    assert.equal(next(2147483647), -2147483648)
    assert.equal(calls, 6)
}
