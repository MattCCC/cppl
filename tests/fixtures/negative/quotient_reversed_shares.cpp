// SPEC: ARITH-007
// The greater divisor leaves less of a dividend, not more. The twin is
// shared_among_more in fixtures/quotient_bounds.cpp.
#include <cstdint>

verified pure std::int64_t shared_among_fewer(std::int64_t value, std::int64_t fewer, std::int64_t more)
    expects(value >= 0 && fewer >= 1 && fewer <= more)
    ensures(result <= value / more)
{
    return value / fewer;
}

int main()
{
    return shared_among_fewer(100, 7, 7) == 14 ? 0 : 1;
}
