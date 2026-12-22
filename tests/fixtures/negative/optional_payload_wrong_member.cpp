// SPEC: STDMODEL-003, TCB-LIB-012
// The payload's members are stated one by one: the target level is the
// payload's `level`, not its `count`, so a postcondition claiming it of
// `count` does not hold.
#include <cstdint>
#include <optional>

struct Reading {
    std::int64_t count = 0;
    int level = 0;
};

verified std::optional<Reading> at_level(const Reading& value, int target)
    ensures (result.has_value() ==> (*result).count == target)
{
    if (target < 0 || target > 6) {
        return std::nullopt;
    }
    return Reading{value.count, target};
}
