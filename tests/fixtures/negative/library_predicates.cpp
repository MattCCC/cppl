// SPEC: ARITH-008, FLOAT-003, STDOBL-043
#include <bit>
#include <cmath>
#include <limits>
#include <utility>

verified bool signed_wrap()
    ensures (result)
{
    return std::cmp_equal(-1, ~0u);
}

verified bool byte_overflow()
    ensures (result)
{
    return std::in_range<unsigned char>(256);
}

verified bool zero_bit()
    ensures (result)
{
    return std::has_single_bit(0u);
}

verified bool byte_width()
    ensures (result)
{
    unsigned char x = 1;
    return std::countl_zero(x) == 31;
}

verified bool nan_order()
    ensures (result)
{
    return std::islessgreater(std::numeric_limits<double>::quiet_NaN(), 0.0);
}
