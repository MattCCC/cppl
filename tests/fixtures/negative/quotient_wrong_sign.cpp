// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// The case of a positive y is guarded by the bound of a negative product:
// INT64_MIN / y is negative, so a positive x never falls below it, and
// 4611686018427387904 * 2 is formed. The twin is product_fits in
// fixtures/quotient_bounds.cpp.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified bool product_fits_wrong_sign(std::int64_t x, std::int64_t y, std::int64_t &product)
    expects(x > 0 && y > 0)
    ensures(result == true ==> product == x * y)
{
    if (x < INT64_MIN_VALUE / y)
    {
        return false;
    }
    product = x * y;
    return true;
}

int main()
{
    std::int64_t product = 0;
    return product_fits_wrong_sign(3, 4, product) ? 0 : 1;
}
