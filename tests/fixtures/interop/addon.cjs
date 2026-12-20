// SPEC: FFI-001, FFI-008. Exercise the exported callback in its own env.
const assert = require("node:assert/strict")
const score = require(process.argv[2])
let conversions = 0
const convertible = { [Symbol.toPrimitive]() { ++conversions; return 37 } }
for (const input of [[], [0, 1], [1, 2, 3], [null], ["7"], [7n], [{}],
                     [convertible], [new Number(37)], [undefined], [Symbol("score")],
                     [Number.MIN_VALUE], [Number.MAX_VALUE], [100.00000000000001],
                     [NaN], [Infinity], [-Infinity], [0.25], [-1], [101], [2 ** 32]]) {
    assert.throws(() => score(...input), TypeError)
    assert.equal(score(1), 99)
}
assert.equal(conversions, 0)
assert.equal(score(-0), 100)
assert.equal(score(37), 63)
assert.equal(score(100), 0)
