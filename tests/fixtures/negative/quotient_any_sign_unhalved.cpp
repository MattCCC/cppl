// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// Neither case of the dividend's sign keeps a quotient by 1 a step inside
// int64. The twin is quotient_and_one in fixtures/quotient_bounds.cpp, whose
// divisor is at least 2.
#include <cstdint>

verified pure std::int64_t quotient_and_one_any(std::int64_t value, std::int64_t divisor)
    expects(divisor >= 1)
    ensures(result == value / divisor + 1)
{
    return value / divisor + 1;
}

int main()
{
    return quotient_and_one_any(7, 2) == 4 ? 0 : 1;
}
