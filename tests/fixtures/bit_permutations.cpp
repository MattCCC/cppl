// SPEC: STDMODEL-001, ARITH-008, STDOBL-043, ERASE-003
#include <bit>

verified unsigned rotate_word(unsigned x, int n)
    ensures (result == std::rotl(x, n))
{
    return std::rotl(x, n);
}

verified bool directions()
    ensures (result)
{
    const unsigned char byte = 129;
    return std::rotl(byte, -1) == 192 && std::rotr(2147483648u, -33) == 1u &&
           std::rotl(9u, -2147483647 - 1) == 9u && std::rotr(1ull, 65) == 9223372036854775808ull;
}

verified bool byte_order()
    ensures (result)
{
    const unsigned short pair = 4660;
    const unsigned char byte = 17;
    return std::byteswap(pair) == 13330 && std::byteswap(byte) == byte &&
           std::byteswap(-2147483647 - 1) == 128 && std::byteswap(128) == -2147483647 - 1;
}

verified bool powers()
    ensures (result)
{
    const unsigned char last = 128;
    return std::bit_ceil(0u) == 1u && std::bit_ceil(1u) == 1u && std::bit_ceil(9u) == 16u &&
           std::bit_ceil(last) == 128 && std::bit_ceil(2147483648u) == 2147483648u;
}

int main() {
    return rotate_word(1, -1) == 2147483648u && rotate_word(6, 33) == 12 && directions() && byte_order() && powers()
               ? 0
               : 1;
}
