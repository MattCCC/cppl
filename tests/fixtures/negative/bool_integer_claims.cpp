// SPEC: EXPR-007
// What a `bool` used as an integer cannot let through: it is 1 where it holds
// and 0 where it fails, and nothing else, so a claim with the values swapped,
// one value on every route, or a count that misses a comparison is refused.
// The accepted counterpart is `fixtures/bool_integers.cpp`, driven by
// `e2e/bool_integers.sh`.

verified bool nonzero(unsigned x)
    ensures (result == (x != 0u))
{
    return x != 0u;
}

verified unsigned swapped(unsigned x)
    ensures (result == (x != 0u ? 7u : 8u))
{
    const bool f = x != 0u;
    return f + 7u;
}

verified unsigned always(unsigned x)
    ensures (result == 8u)
{
    return (x != 0u) + 7u;
}

verified unsigned converted(unsigned x)
    ensures (result == 0u)
{
    const bool f = x > 3u;
    unsigned u = f;
    return u;
}

verified unsigned missed(unsigned x)
    ensures (result == (x > 5u ? 2u : 1u))
{
    const bool some = x > 0u;
    const bool many = x > 5u;
    return some + many;
}

verified unsigned negated(unsigned x)
    ensures (result == (x > 3u ? 2u : 1u))
{
    const bool big = x > 3u;
    return !big + 1u;
}

verified unsigned called(unsigned x)
    ensures (result == (x != 0u ? 7u : 8u))
{
    return nonzero(x) + 7u;
}

// SPEC: ARITH-013, EXPR-018
// A compound assignment converts its result back to `bool`: 2 is true, and
// true plus one is still true.
verified bool kept(bool f, unsigned x)
    expects (x == 2u)
    ensures (result == f)
{
    f |= x;
    return f;
}

verified bool carried(bool x)
    ensures (result == !x)
{
    bool f = true;
    f += x;
    return f;
}

verified bool unchanged(unsigned x)
    ensures (result == (x > 3u))
{
    bool f = x > 3u;
    f ^= true;
    return f;
}

int main() {
    return 0;
}
