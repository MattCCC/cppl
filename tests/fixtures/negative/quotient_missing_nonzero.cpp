// SPEC: ARITH-007, DEFINEDBEHAVIOR-001
// The guard divides by y before y == 0 is excluded. The twin is
// product_fits in fixtures/quotient_bounds.cpp.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified bool product_fits_zero_divisor(std::int64_t x, std::int64_t y, std::int64_t &product)
    expects(x > 0 && y >= 0)
    ensures(result == true ==> product == x * y)
{
    if (x > INT64_MAX_VALUE / y)
    {
        return false;
    }
    product = x * y;
    return true;
}

int main()
{
    std::int64_t product = 0;
    return product_fits_zero_divisor(3, 4, product) ? 0 : 1;
}
