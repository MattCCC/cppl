// SPEC: ARITH-005, CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037
// Ranges of bitwise operators of two and of three unknowns (SPEC.md 29.4).
//
// Where two values are both below a power of two, the bits of each from that
// power's position on are zero, and so are those of `x | y` and `x ^ y`: both
// are below it as well. An operand that is itself `&` or `|` of two unknowns is
// bounded by what its own operands bound. Each claim is proven by lemmas the
// kernel checks, over the bits the core states each operator by. The refused
// counterparts are `negative/twins/bit_ranges.cpp`, driven by
// `negative/bit_ranges.sh`. `main` runs every function and checks what it
// computes.

// ---- below a power of two ----------------------------------------------------

verified unsigned merged(unsigned x, unsigned y)
    expects (x <= 255u && y <= 255u)
    ensures (result <= 255u)
{
    return x | y;
}

// 1000 is no power of two, and the least above both operands is 1024.
verified unsigned toggled(unsigned x, unsigned y)
    expects (x < 1000u && y < 1000u)
    ensures (result < 1024u)
{
    return x ^ y;
}

verified unsigned long long wide(unsigned long long x, unsigned long long y)
    expects (x <= 4294967295ull && y <= 4294967295ull)
    ensures (result <= 4294967295ull && result >= x)
{
    return x | y;
}

// Promoted to `int`, each operand keeps the range of its type.
verified int bytes(unsigned char x, unsigned char y)
    ensures (result >= 0 && result <= 255)
{
    return x | y;
}

verified int packed(unsigned char high, unsigned char low)
    ensures (result >= low && result <= 65535)
{
    return (high << 8) | low;
}

// Neither has its sign bit, so the result has none.
verified int unsigned_still(int x, int y)
    expects (x >= 0 && y >= 0)
    ensures (result >= 0 && result >= x)
{
    return x | y;
}

// ---- three operands ----------------------------------------------------------

verified unsigned shared(unsigned x, unsigned y, unsigned z)
    ensures (result <= x && result <= y && result <= z)
{
    return x & y & z;
}

verified unsigned any(unsigned x, unsigned y, unsigned z)
    ensures (result >= x && result >= y && result >= z)
{
    return x | y | z;
}

verified unsigned channels(unsigned x, unsigned y, unsigned z)
    expects (x <= 255u && y <= 255u && z <= 255u)
    ensures (result <= 255u)
{
    return x | y | z;
}

verified unsigned selected(unsigned x, unsigned y, unsigned z)
    ensures (result <= z)
{
    return (x | y) & z;
}

int main() {
    if (merged(0xF0u, 0x3Cu) != 0xFCu || toggled(999u, 24u) != 1023u || wide(1ull << 31, 1ull) != 2147483649ull) {
        return 1;
    }
    if (bytes(200, 100) != 236 || packed(0x12, 0x34) != 0x1234 || unsigned_still(12, 10) != 14) {
        return 2;
    }
    if (shared(14u, 11u, 7u) != 2u || any(1u, 2u, 4u) != 7u) {
        return 3;
    }
    if (channels(0x80u, 0x40u, 0x01u) != 0xC1u || selected(12u, 3u, 6u) != 6u) {
        return 4;
    }
    return 0;
}
