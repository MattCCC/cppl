// SPEC: EXPR-002, EXPR-015, VERIFIED-019, TERMINATION-007
// A call beside another one owes what it owes before the other has returned, and
// a call in an arm C++ does not evaluate establishes nothing.
#include <array>

type Small = unsigned where (self < 4u);

verified unsigned check(unsigned x)
    ensures (x < 4u && result == 0u)
{
    if (x >= 4u) {
        throw 1;
    }
    return 0u;
}

verified unsigned positive(unsigned x)
    ensures (x > 0u && result == 0u)
{
    if (x == 0u) {
        throw 1;
    }
    return 0u;
}

verified unsigned small(unsigned x)
    expects (x < 4u)
    ensures (result < 4u)
{
    return x;
}

verified unsigned refined(Small x)
    ensures (result < 4u)
{
    return x;
}

verified unsigned both(unsigned a, unsigned b)
    ensures (true)
{
    return a + b;
}

verified unsigned prefix(const unsigned* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    return n;
}

verified unsigned call(unsigned i)
    ensures (true)
{
    return check(i) + small(i);
}

verified unsigned argument(unsigned i)
    ensures (true)
{
    return both(check(i), small(i));
}

verified unsigned library(unsigned i)
    ensures (true)
{
    const std::array<unsigned, 4> a{1u, 2u, 3u, 4u};
    return check(i) + a[i];
}

verified unsigned refinement(unsigned i)
    ensures (true)
{
    return check(i) + refined(i);
}

verified unsigned capability(const unsigned* p, unsigned n)
    expects (readable(p, 3u))
    ensures (true)
{
    return check(n) + prefix(p, n);
}

verified unsigned descent(unsigned n)
    ensures (true)
    decreases (n)
{
    return positive(n) + descent(n - 1u);
}

verified unsigned other_arm(unsigned i, bool c)
    ensures (true)
{
    return 1u + (c ? check(i) : small(i));
}

verified unsigned unselected_arm(unsigned i, bool c)
    ensures (i < 4u)
{
    return 1u + (c ? check(i) : 0u);
}

verified unsigned unselected_operand(unsigned i, bool c)
    ensures (i < 4u)
{
    const bool read = c && check(i) == 0u;
    return read ? 1u : 0u;
}

verified unsigned unselected_twice(unsigned i, bool c, bool d)
    ensures (!c || i < 4u)
{
    return 1u + (c ? (d ? check(i) : 0u) : 0u);
}
