// SPEC: EXPR-007
// A `bool` used as an integer: C++ promotes or converts it to 0 or 1
// ([conv.prom], [conv.integral]), whether it is a comparison written in place,
// a local holding one, a parameter or a verified call's result. Arithmetic
// reads a comparison computed as a value as an unknown zero or one, so the
// search takes cases on the comparison and restates the goal, or the premise,
// with each case's value; the kernel checks every step.
// The refused counterparts are driven by `negative/bool_integers.sh`.

#include <cstdio>

verified bool nonzero(unsigned x)
    ensures (result == (x != 0u))
{
    return x != 0u;
}

verified bool positive(int x)
    ensures (result == (x > 0))
{
    return x > 0;
}

// A comparison written in place.
verified unsigned direct(unsigned x)
    ensures (result == (x != 0u ? 8u : 7u))
{
    return (x != 0u) + 7u;
}

// A local holding a comparison, added and converted.
verified unsigned held(unsigned x)
    ensures (result == (x != 0u ? 8u : 7u))
{
    const bool f = x != 0u;
    return f + 7u;
}

verified unsigned converted(unsigned x)
    ensures (result == (x > 3u ? 1u : 0u))
{
    const bool f = x > 3u;
    unsigned u = f;
    return u;
}

// Two comparisons, each taken cases on.
verified unsigned both(unsigned x)
    ensures (result == (x > 5u ? 2u : (x > 0u ? 1u : 0u)))
{
    const bool some = x > 0u;
    const bool many = x > 5u;
    return some + many;
}

// A negated one, and one subtracted as an `int`.
verified unsigned negated(unsigned x)
    ensures (result == (x > 3u ? 1u : 2u))
{
    const bool big = x > 3u;
    return !big + 1u;
}

verified int sign(int a, int b)
    ensures (result == (a < b ? 1 : 0) - (b < a ? 1 : 0))
{
    const bool below = a < b;
    const bool above = b < a;
    return below - above;
}

// A local a branch sets.
verified unsigned assigned(unsigned x)
    ensures (result == (x > 3u ? 2u : 1u))
{
    bool f = false;
    if (x > 3u) {
        f = true;
    }
    return f + 1u;
}

// A parameter.
verified unsigned from_parameter(bool f)
    ensures (result == (f ? 8u : 7u))
{
    return f + 7u;
}

// Verified calls' results.
verified unsigned called(unsigned x)
    ensures (result == (x != 0u ? 8u : 7u))
{
    return nonzero(x) + 7u;
}

verified unsigned scaled(unsigned x)
    ensures (result == (x != 0u ? 5u : 0u))
{
    return nonzero(x) * 5u;
}

verified int counted(int x, int y)
    ensures (result == (x > 0 ? 1 : 0) + (y > 0 ? 1 : 0))
{
    return positive(x) + positive(y);
}

// A loop adding a comparison each iteration.
verified unsigned tallied(unsigned n)
    expects (n <= 100u)
    ensures (result == (n > 0u ? n - 1u : 0u))
{
    unsigned count = 0u;
    for (unsigned i = 0u; i < n; i = i + 1u)
        invariant ((i <= n) && (count == (i > 0u ? i - 1u : 0u)))
        decreases (n - i)
    {
        const bool later = i > 0u;
        count = count + later;
    }
    return count;
}

// SPEC: ARITH-013, EXPR-018
// A compound assignment on a `bool` computes at `int`, or at the type of its
// other operand, and converts the value back: zero is false, any other true.
verified bool either(unsigned x, unsigned y)
    ensures (result == (x > 3u || y > 3u))
{
    bool f = false;
    if (x > 3u) {
        f = true;
    }
    f |= y > 3u;
    return f;
}

verified bool narrowed(unsigned x)
    ensures (result == (x > 3u))
{
    bool f = true;
    f &= x > 3u;
    return f;
}

verified bool flipped(unsigned x)
    ensures (result == (x <= 3u))
{
    bool f = x > 3u;
    f ^= true;
    return f;
}

verified bool flagged(unsigned x)
    ensures (result == (x != 0u))
{
    bool f = false;
    f |= x;
    return f;
}

verified bool summed(bool x)
    ensures (result)
{
    bool f = true;
    f += x;
    return f;
}

// Two values neither of which is known.
verified bool joined(bool x, bool y)
    ensures (result == (x || y))
{
    x |= y;
    return x;
}

verified bool common(bool x, bool y)
    ensures (result == (x && y))
{
    x &= y;
    return x;
}

verified bool differing(bool x, bool y)
    ensures (result == (x != y))
{
    x ^= y;
    return x;
}

verified bool ordered(int x, int y, int z)
    ensures (result == (x < y && y < z))
{
    bool f = x < y;
    f &= y < z;
    return f;
}

int main() {
    std::printf("%u %u %u %u %u %u %u\n", direct(0u), direct(4u), held(0u), held(9u), converted(2u), converted(5u),
                both(0u));
    std::printf("%u %u %u %u %d %d %u %u\n", both(3u), both(8u), negated(1u), negated(7u), sign(1, 4), sign(4, 1),
                assigned(2u), assigned(9u));
    std::printf("%u %u %u %u %u %d %u\n", from_parameter(false), from_parameter(true), called(0u), called(2u),
                scaled(6u), counted(3, -3), tallied(5u));
    std::printf("%d %d %d %d %d %d\n", either(1u, 4u), either(1u, 2u), narrowed(4u), flipped(4u), flagged(2u),
                summed(true));
    std::printf("%d %d %d %d %d\n", joined(false, true), common(true, false), differing(true, true), ordered(1, 2, 3),
                ordered(1, 2, 2));
    return 0;
}
