// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// The guard lets one more factor through than INT64_MAX / y allows:
// 4611686018427387904 * 2 is 2^63. The twin is product_fits in
// fixtures/quotient_bounds.cpp.
#include <cstdint>
#include <limits>

constexpr std::int64_t INT64_MAX_VALUE = std::numeric_limits<std::int64_t>::max();
constexpr std::int64_t INT64_MIN_VALUE = std::numeric_limits<std::int64_t>::min();

verified bool product_fits_off_by_one(std::int64_t x, std::int64_t y, std::int64_t &product)
    expects(x > 0 && y > 0)
    ensures(result == true ==> product == x * y)
{
    if (x - 1 > INT64_MAX_VALUE / y)
    {
        return false;
    }
    product = x * y;
    return true;
}

int main()
{
    std::int64_t product = 0;
    return product_fits_off_by_one(3, 4, product) ? 0 : 1;
}
