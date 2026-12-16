// SPEC: ARITH-007
// A divisor of 4 leaves less than a third. The twin is shared_among_few in
// fixtures/quotient_bounds.cpp, whose divisor is at most 3.
#include <cstdint>

verified pure std::int64_t shared_among_more(std::int64_t value, std::int64_t divisor)
    expects(value >= 0 && divisor >= 1 && divisor <= 4)
    ensures(result >= value / 3)
{
    return value / divisor;
}

int main()
{
    return shared_among_more(12, 3) == 4 ? 0 : 1;
}
