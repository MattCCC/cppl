// SPEC: STDMODEL-001
// The bit functions of <bit> beyond the counting ones.
#include <bit>

verified unsigned true_rotation_by_zero(unsigned x)
    ensures (result == x)
{
    return std::rotl(x, 0);
}

verified unsigned true_rotation_by_the_width(unsigned x)
    ensures (result == x)
{
    return std::rotl(x, 32);
}

verified unsigned true_rotation_of_the_highest_bit()
    ensures (result == 1u)
{
    const unsigned x = 2147483648u;
    return std::rotl(x, 1);
}

verified unsigned true_rotation_and_back()
    ensures (result == 305419896u)
{
    const unsigned x = 305419896u;
    return std::rotr(std::rotl(x, 7), 7);
}

verified unsigned true_floor_of_a_power()
    ensures (result == 4096u)
{
    const unsigned x = 5000u;
    return std::bit_floor(x);
}

verified unsigned true_ceiling_of_a_power()
    ensures (result == 8192u)
{
    const unsigned x = 5000u;
    return std::bit_ceil(x);
}

verified int true_width()
    ensures (result == 13)
{
    const unsigned x = 5000u;
    return std::bit_width(x);
}

verified bool true_single_bit()
    ensures (result == false)
{
    const unsigned x = 0u;
    return std::has_single_bit(x);
}

verified unsigned true_byte_swap()
    ensures (result == 2018915346u)
{
    const unsigned x = 305419896u;
    return std::byteswap(x);
}

verified unsigned false_rotation_is_a_shift()
    ensures (result == 0u)
{
    const unsigned x = 2147483648u;
    return std::rotl(x, 1);
}
