// SPEC: CONSTRUCT-044, ARITH-006, ARITH-003
// A three-way comparison converts its operands as any arithmetic comparison
// does: a `short`, an `unsigned short`, a `signed char`, an `unsigned char`, a
// narrow bit-field and an unscoped enumeration of a narrow underlying type
// are each promoted to `int` first, so -1 orders below 65535, 255 and every
// such enumerator. Each function claims the order the operands would have
// were they converted to unsigned instead, so each is refused; the accepted
// twin is `fixtures/objects_adversarial.cpp`.
#include <compare>

struct Bits {
    unsigned low : 3;
};

verified bool short_order(short a, unsigned short b)
    expects (a == -1 && b == 65535u)
    ensures (result)
{
    return (a <=> b) > 0;
}

verified bool bit_order(Bits bits)
    expects (bits.low == 0u)
    ensures (result)
{
    return (bits.low <=> -1) < 0;
}

enum Small : unsigned char { big = 200 };

verified bool enum_order(Small s)
    expects (s == big)
    ensures (result)
{
    return (s <=> -1) < 0;
}

verified bool char_order(signed char a, unsigned char b)
    expects (a == -1 && b == 255u)
    ensures (result)
{
    return (a <=> b) > 0;
}

int main() {
    return 0;
}
