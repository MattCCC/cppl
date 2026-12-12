// SPEC: STDMODEL-003, DEFINEDBEHAVIOR-027
// Assigning `std::nullopt` replaces the struct the optional held, so reading its
// payload afterwards owes a state nothing establishes, in the body and in the
// postcondition alike: there even a claim any payload would satisfy is not
// defined, read under the outcome of `||` that rules the state out.
#include <cstdint>
#include <optional>

struct Reading {
    std::int64_t count = 0;
    int level = 0;
};

verified std::int64_t emptied(const Reading& value)
    ensures (result == value.count)
{
    std::optional<Reading> o = value;
    o = std::nullopt;
    const Reading d = *o;
    return d.count;
}

verified std::optional<Reading> cleared(const Reading& value)
    ensures (result.has_value() || (*result).count == (*result).count)
{
    std::optional<Reading> o = value;
    o.reset();
    return o;
}
