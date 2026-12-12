// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// A divisor of 1 leaves the quotient INT64_MIN itself, and one less leaves
// int64. The twin is quotient_minus_one in fixtures/quotient_bounds.cpp, whose
// divisor is at least 2.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified pure std::int64_t quotient_minus_one_any(std::int64_t value, std::int64_t divisor)
    expects(divisor >= 1 && value <= 0)
    ensures(result == value / divisor - 1)
{
    return value / divisor - 1;
}

int main()
{
    return quotient_minus_one_any(-7, 2) == -4 ? 0 : 1;
}
