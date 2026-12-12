// SPEC: STDMODEL-003, SPECEXPR-002, ARITH-010
// A postcondition reads the payload of a result that is empty on one path, and
// nothing in the clause shows it held: the read owes the engaged state where the
// clause evaluates it, which that path does not establish. Its accepted twin,
// guarded by `result.has_value() ->`, is `at_level` in
// fixtures/optional_struct_payloads.cpp.
#include <cstdint>
#include <optional>

struct Reading {
    std::int64_t count = 0;
    int level = 0;
};

verified std::optional<Reading> at_level(const Reading& value, int target)
    ensures ((*result).level == target)
{
    if (target < 0 || target > 6) {
        return std::nullopt;
    }
    return Reading{value.count, target};
}
