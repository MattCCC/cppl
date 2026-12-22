// SPEC: STDMODEL-003, R.6
// Two reference parameters may be one object, and a reference parameter may be
// the object an input refers to: called as `matched(x, y, y, x)`, the second
// write replaces the first and the inputs read at return are the outputs. So
// a postcondition relating each output to its own input is not one this body
// establishes on every call. Its accepted twin writes the two members of one
// output and states the inputs at entry (`matched` in
// fixtures/optional_struct_payloads.cpp).
#include <cstdint>
#include <optional>

struct Reading {
    std::int64_t count = 0;
    int level = 0;
};

verified std::optional<Reading> at_level(const Reading& value, int target)
    ensures (result.has_value() ==> ((*result).level == target && (*result).count == value.count))
{
    if (value.level != target) {
        return std::nullopt;
    }
    return value;
}

verified bool matched(const Reading& a, const Reading& b, Reading& outA, Reading& outB)
    ensures (result ==> (outA.count == a.count && outB.count == b.count))
{
    const std::optional<Reading> levelledA = at_level(a, a.level);
    const std::optional<Reading> levelledB = at_level(b, a.level);
    if (!levelledA || !levelledB) {
        return false;
    }
    outA = *levelledA;
    outB = *levelledB;
    return true;
}
