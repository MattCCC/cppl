// SPEC: STDMODEL-001, ARITH-008, FLOAT-003, STDOBL-043, ERASE-003
#include <bit>
#include <cmath>
#include <limits>
#include <utility>

verified bool signed_boundary(int x, unsigned y)
    ensures (result == std::cmp_less(x, y))
{
    return std::cmp_less(x, y);
}

verified bool fits_byte(int x)
    ensures (result == std::in_range<unsigned char>(x))
{
    return std::in_range<unsigned char>(x);
}

verified bool exact_values()
    ensures (result)
{
    return std::cmp_less(-1, 0u) && std::cmp_equal(1u, 1) && std::cmp_not_equal(-1, ~0u) && std::cmp_greater(1u, -1) &&
           std::cmp_greater_equal(3u, 3) && std::cmp_less_equal(-1, 0u) && std::in_range<unsigned char>(255) &&
           !std::in_range<unsigned char>(256) && !std::in_range<unsigned>(-1);
}

verified bool bits()
    ensures (result)
{
    unsigned char x = 24;
    return std::popcount(x) == 2 && std::countl_zero(x) == 3 && std::countr_zero(x) == 3 &&
           std::countl_one(0xF0000000u) == 4 && std::countr_one(7u) == 3 && std::bit_width(0u) == 0 &&
           std::bit_floor(37u) == 32u && std::has_single_bit(16u) && !std::has_single_bit(0u);
}

verified bool floating_order()
    ensures (result)
{
    double nan = std::numeric_limits<double>::quiet_NaN();
    return std::isunordered(nan, 0.0) && !std::islessgreater(nan, 0.0) && std::isless(1.0, 2.0) &&
           std::islessequal(-0.0, 0.0) && std::isgreater(3.0, 2.0) && std::isgreaterequal(1.0, 1.0);
}

int main() {
    return signed_boundary(-1, 0) && !signed_boundary(5, 5) && fits_byte(255) && !fits_byte(-1) && !fits_byte(256) &&
                   exact_values() && bits() && floating_order()
               ? 0
               : 1;
}
