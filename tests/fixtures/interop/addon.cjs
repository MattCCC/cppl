// SPEC: FFI-001, FFI-008. Exercise the exported callback in its own env.
const assert = require("node:assert/strict")
const score = require(process.argv[2])
for (const input of [[], [0, 1], [1, 2, 3], [null], ["7"], [7n], [{}],
                     [NaN], [Infinity], [-Infinity], [0.25], [-1], [101], [2 ** 32]]) {
    assert.throws(() => score(...input), TypeError)
}
assert.equal(score(-0), 100)
assert.equal(score(37), 63)
assert.equal(score(100), 0)
