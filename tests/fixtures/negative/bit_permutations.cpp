// SPEC: STDMODEL-001, ARITH-008, STDOBL-043
#include <bit>

verified unsigned too_large()
    ensures (result != 0u)
{
    return std::bit_ceil(2147483649u);
}

verified unsigned char promoted_byte()
    ensures (result == 128)
{
    const unsigned char byte = 129;
    return std::bit_ceil(byte);
}

verified unsigned unchecked(unsigned x)
    ensures (result == std::bit_ceil(x))
{
    return x;
}

verified unsigned wrong_direction()
    ensures (result == 2u)
{
    return std::rotl(1u, -1);
}

verified unsigned reversed_bits()
    ensures (result == 2147483648u)
{
    return std::byteswap(1u);
}
