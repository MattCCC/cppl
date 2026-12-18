// Bounds of bitwise operators of two unknowns and of shifts by an unknown count
// (SPEC.md ARITH-005, 29.4, Annex T.4, T.5).
//
// The core states `a & b` of two unknowns over every bit of each, and a shift
// by an unknown count as a selection among every count: no primitive of the
// core is a bit operation, and linear arithmetic alone relates neither to its
// operands. Each claim here is proven by evidence the kernel checks: bounds of
// `a & b` from lemmas over its bits summed by blocks of positions, and a goal
// about a shift split on the count, each case the path's premises exclude
// closed by their refutation. Each function is the accepted twin of a claim
// in tests/fixtures/negative/bit_bounds_claims.cpp, refused by
// tests/negative/bit_bounds.sh. `main` runs every function and checks what it
// computes.

// ---- bitwise operators of two unknowns ---------------------------------------

// SPEC: CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037
verified unsigned common(unsigned x, unsigned y)
    ensures (result <= x && result <= y)
{
    return x & y;
}

verified unsigned either(unsigned x, unsigned y)
    ensures (result >= x && result >= y)
{
    return x | y;
}

verified unsigned differing(unsigned x, unsigned y)
    ensures (result <= (x | y))
{
    return x ^ y;
}

// `x | y` is at most `x + y` where the sum does not wrap.
verified unsigned joined(unsigned x, unsigned y)
    expects (x <= 1000u && y <= 1000u)
    ensures (result <= x + y && result <= 2000u)
{
    return x | y;
}

// Operands promoted to `int`: their sum always fits.
verified int promoted(unsigned char x, unsigned char y)
    ensures (result <= x + y && result >= x)
{
    return x | y;
}

// Signed operands, known not negative.
verified int signed_common(int x, int y)
    expects (x >= 0 && y >= 0)
    ensures (result <= x && result <= y && result >= 0)
{
    return x & y;
}

verified unsigned long long wide_common(unsigned long long x, unsigned long long y)
    ensures (result <= x)
{
    return x & y;
}

// SPEC: EXPR-018
verified unsigned masked(unsigned x, unsigned y)
    ensures (result <= y)
{
    unsigned z = x;
    z &= y;
    return z;
}

// ---- shifts by an unknown count ----------------------------------------------

// SPEC: ARITH-005, DEFINEDBEHAVIOR-004
verified unsigned shifted(unsigned x, unsigned k)
    expects (k < 32u)
    ensures (result <= x)
{
    return x >> k;
}

verified unsigned halved(unsigned x, unsigned k)
    expects (k >= 1u && k < 32u)
    ensures (result <= x / 2u)
{
    return x >> k;
}

verified unsigned long long wide_shifted(unsigned long long x, unsigned k)
    expects (k < 64u)
    ensures (result <= x)
{
    return x >> k;
}

verified unsigned grown(unsigned x, unsigned k)
    expects (k < 32u && x < 2u)
    ensures (result >= x)
{
    return x << k;
}

verified int signed_shifted(int x, int k)
    expects (x >= 0 && k >= 0 && k < 31)
    ensures (result <= x && result >= 0)
{
    return x >> k;
}

// SPEC: EXPR-018
verified unsigned shrunk(unsigned x, unsigned k)
    expects (k < 32u)
    ensures (result <= x)
{
    unsigned y = x;
    y >>= k;
    return y;
}

// SPEC: ARITH-005, ARITH-009, DEFINEDBEHAVIOR-004, DEFINEDBEHAVIOR-005
// At a leaf of one shift, prove the remaining count in the goal or guard.
verified unsigned long long successive(unsigned long long x, unsigned k)
    expects (k < 63u)
    ensures (result <= x >> k)
{
    return x >> (k + 1u);
}

verified unsigned long long twice_shifted(unsigned long long x, unsigned i, unsigned j)
    expects (i < 64u && j < 64u && i + j == 63u)
    ensures (result == x << 63u)
{
    return (x << i) << j;
}

verified int guarded_shift(int value, unsigned count)
    expects (count < 31u && 0 <= value && value <= 2147483647 >> (count + 1u))
    ensures (result >= 0)
{
    return value << count;
}

// SPEC: ARITH-013. Both bool operands promote before the update.
verified bool bool_mask(bool a, bool b)
    ensures (result == (a != b))
{
    a ^= b;
    return a;
}

verified bool bool_union(bool a, bool b)
    ensures (result == (a || b))
{
    a |= b;
    return a;
}

verified bool bool_both(bool a, bool b)
    ensures (result == (a && b))
{
    a &= b;
    return a;
}

int main() {
    if (common(12u, 10u) != 8u || either(12u, 10u) != 14u || differing(12u, 10u) != 6u) {
        return 1;
    }
    if (joined(1000u, 24u) != 1016u || promoted(200, 100) != 236 || signed_common(12, 10) != 8) {
        return 2;
    }
    if (wide_common(0xFFFF0000FFFFull, 0xFF00FF00FF00ull) != 0xFF000000FF00ull || masked(0xF0u, 0x3Cu) != 0x30u) {
        return 3;
    }
    if (shifted(100u, 3u) != 12u || halved(100u, 1u) != 50u || wide_shifted(1ull << 40, 40u) != 1ull) {
        return 4;
    }
    if (grown(1u, 5u) != 32u || signed_shifted(100, 2) != 25 || shrunk(4096u, 31u) != 0u) {
        return 5;
    }
    for (unsigned k = 0; k < 64; ++k) {
        if (twice_shifted(3, k, 63u - k) != 0x8000000000000000ull ||
            (k < 63 && successive(~0ull, k) != (~0ull >> (k + 1))) ||
            (k < 31 && guarded_shift(2147483647 >> (k + 1), k) != ((2147483647 >> (k + 1)) << k))) {
            return 6;
        }
    }
    for (unsigned flags = 0; flags < 4; ++flags) {
        const bool a = (flags & 1u) != 0;
        const bool b = (flags & 2u) != 0;
        if (bool_mask(a, b) != (a != b) || bool_union(a, b) != (a || b) || bool_both(a, b) != (a && b)) {
            return 7;
        }
    }
    return 0;
}
