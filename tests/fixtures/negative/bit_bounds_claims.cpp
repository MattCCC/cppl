// What bounds of bitwise operators and of shifts by an unknown count cannot let
// through (SPEC.md ARITH-005, 29.4, Annex T.4, T.5): each claim is one step past
// what C++ computes, so the lemmas that prove its twin do not prove it. The
// accepted counterpart is `fixtures/bit_bounds.cpp`, driven by
// `e2e/bit_bounds.sh`; tests/negative/bit_bounds.sh pins each refusal.

// `x & y` is `x` where `y` has every bit `x` has.
verified unsigned strictly_common(unsigned x, unsigned y)
    ensures (result < x)
{
    return x & y;
}

// `x + y` wraps where the two share their top bit, and `x | y` does not.
verified unsigned unbounded_join(unsigned x, unsigned y)
    ensures (result <= x + y)
{
    return x | y;
}

// `x ^ y` is `x | y` where the two share no bit.
verified unsigned strictly_differing(unsigned x, unsigned y)
    ensures (result < (x | y))
{
    return x ^ y;
}

// A negative operand has its sign bit, which `x & y` may clear.
verified int negative_common(int x, int y)
    ensures (result <= x)
{
    return x & y;
}

// A count of 0 shifts nothing.
verified unsigned unhalved(unsigned x, unsigned k)
    expects (k < 32u)
    ensures (result <= x / 2u)
{
    return x >> k;
}

// A left shift reduces past the greatest value.
verified unsigned wrapped(unsigned x, unsigned k)
    expects (k < 32u)
    ensures (result >= x)
{
    return x << k;
}

// SPEC: ARITH-005, ARITH-013, DEFINEDBEHAVIOR-004
verified unsigned long long successive_past(unsigned long long x, unsigned k)
    expects (k < 64u)
    ensures (result <= x >> k)
{
    return x >> (k + 1u);
}

verified unsigned long long wrong_total(unsigned long long x, unsigned i, unsigned j)
    expects (i < 64u && j < 64u && i + j <= 63u)
    ensures (result == x << 63u)
{
    return (x << i) << j;
}

verified bool wrong_mask(bool a, bool b)
    ensures (result == (a || b))
{
    a ^= b;
    return a;
}

int main() {
    return 0;
}
