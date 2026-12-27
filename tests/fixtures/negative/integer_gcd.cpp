// SPEC: STDMODEL-001, STDOBL-043, ARITH-008
#include <numeric>

verified unsigned common_but_smaller()
    ensures (result == 3u)
{
    return std::gcd(54u, 24u);
}

verified int first_minimum()
    ensures (true)
{
    return std::gcd(-2147483647 - 1, 2);
}

verified int second_minimum()
    ensures (true)
{
    return std::gcd(2, -2147483647 - 1);
}

verified unsigned dynamic(unsigned a, unsigned b)
    ensures (result == a)
{
    return std::gcd(a, b);
}

verified unsigned in_contract()
    ensures (result == std::gcd(5u, 5u))
{
    return 5u;
}

namespace other {
unsigned gcd(unsigned, unsigned) { return 1u; }
}

verified unsigned namesake()
    ensures (result == 6u)
{
    return other::gcd(54u, 24u);
}
