// SPEC: STDMODEL-003, ARITH-008
// The optional converts the `std::int64_t` it is given to its `int` payload as
// initializing one converts it, and that conversion is defined here only where
// the value fits, which nothing establishes. Its accepted twin bounds the
// value first (`narrowed` in fixtures/optional_struct_payloads.cpp).
#include <cstdint>
#include <optional>

verified std::optional<int> narrowed(std::int64_t a)
    ensures (result.has_value())
{
    return a;
}
