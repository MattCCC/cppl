// SPEC: STDMODEL-001, STDOBL-043, ARITH-008, ERASE-003
#include <numeric>

verified unsigned factors()
    ensures (result == 6u)
{
    const unsigned a = 54u;
    const unsigned b = 24u;
    return std::gcd(a, b);
}

verified unsigned identity(unsigned a)
    ensures (result == a)
{
    return std::gcd(a, 0u);
}

verified bool signs()
    ensures (result)
{
    return std::gcd(-42, -56) == 14 && std::gcd(0, -17) == 17 && std::gcd(-9, 0) == 9;
}

verified bool boundaries()
    ensures (result)
{
    return std::gcd(0u, 0u) == 0u && std::gcd(0xffffffffu, 0x10001u) == 65537u &&
           std::gcd(0x8000000000000000ull, 0xffffffffffffffffull) == 1ull;
}

int main() {
    return factors() == 6u && identity(21u) == 21u && signs() && boundaries() ? 0 : 1;
}
