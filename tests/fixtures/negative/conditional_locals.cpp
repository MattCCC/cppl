// Each function claims or uses something one arm of a conditional local does
// not give. The true twins are in `../conditional_locals.cpp`.
verified unsigned positive(unsigned x)
    expects (x > 0u)
    ensures (result == x)
{
    return x;
}

// Never read, but the call in its arm still owes `x > 0`.
verified unsigned unread_call(unsigned x, bool p)
    ensures (result == 0u)
{
    unsigned called = p ? positive(x) : 1u;
    return 0u;
}

// Never read, but 10 would enter `Small`.
type Small = unsigned where (self < 10u);

verified unsigned unread_crossing(unsigned x)
    ensures (result == 0u)
{
    Small crossed = x < 11u ? x : 9u;
    return 0u;
}

// 10 is returned where `b` is not zero.
verified unsigned one_branch(unsigned a, unsigned b)
    ensures (result <= 9u)
{
    unsigned digit = a < 11u ? a : 9u;
    if (b == 0u) {
        return 0u;
    }
    return digit;
}

// The order of the reads decides the sign.
verified unsigned spread(unsigned a, unsigned b)
    ensures (result == b - a)
{
    unsigned lo = a < b ? a : b;
    unsigned hi = a < b ? b : a;
    return hi - lo;
}

// The local before it is not read, which says nothing about this one.
verified unsigned after_unread(bool p, unsigned x)
    ensures (result == 1u)
{
    unsigned seen = p ? 1u : 2u;
    unsigned other = x == 3u ? 0u : 1u;
    return other;
}
