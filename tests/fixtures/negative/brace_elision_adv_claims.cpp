// SPEC: CONSTRUCT-112, REFINEOBL-002, EXPR-002
// Aggregate initializers that leave out a nested member's braces, attacked
// where a claim reads the wrong position or an element does not fit (SPEC.md
// CONSTRUCT-112, REFINEOBL-002, EXPR-002). Two elements fill a nested member,
// so the next member is zero; an array of aggregates is read one member off
// and past its last element; an array member's second element is not the
// count; a list is left out of its braces when it is returned and when it is
// assigned, each claimed one member off; a `std::array` member's element is
// not the count; one element for an array leaves the count zero; an array of
// arrays read one off; braces in the middle start an element afresh, so the
// next element is not the one claimed; a bit-field elided into takes a value
// it does not fit; and the elements of a refined aggregate break its
// predicate. Each is refused. The true counterparts are in
// `brace_elision_adversarial.cpp`.
#include <array>

struct In {
    unsigned a;
    unsigned b = 7u;
};

struct Out {
    In in;
    unsigned c;
};

struct P {
    unsigned a;
    unsigned b;
};

struct Arr {
    unsigned v[3];
    unsigned n;
};

struct Pair {
    unsigned v[2];
    unsigned n;
};

struct Std {
    std::array<unsigned, 2> a;
    unsigned n;
};

struct Bits {
    unsigned lo : 2;
    unsigned hi;
};

struct BitsOut {
    Bits bits;
    unsigned c;
};

type Ordered = P where (self.a <= self.b);

verified unsigned partial_wrong(unsigned x)
    ensures (result == 2u)
{
    const Out o{x, 2u};
    return o.c;
}

verified unsigned array_of_wrong(unsigned x)
    ensures (result == 3u)
{
    const P ps[2] = {x, 2u, 3u, 4u};
    return ps[0].b;
}

verified unsigned array_partial(unsigned x)
    ensures (result == 3u)
{
    const P ps[2] = {x, 2u, 3u};
    return ps[1].b;
}

verified unsigned array_member_wrong(unsigned x)
    ensures (result == 3u)
{
    const Pair a{x, 2u, 3u};
    return a.v[1];
}

verified Out returned(unsigned x)
    ensures (result.c == 2u)
{
    return Out{x, 2u, 3u};
}

verified unsigned assigned(unsigned x)
    ensures (result == 2u)
{
    Out o{0u, 0u, 0u};
    o = Out{x, 2u, 3u};
    return o.c;
}

verified unsigned std_array_wrong(unsigned x)
    ensures (result == 3u)
{
    const Std s{x, 2u, 3u};
    return s.a[1];
}

verified unsigned one_element_wrong(unsigned x)
    ensures (result == x)
{
    const Arr a{x};
    return a.n;
}

verified unsigned matrix_wrong(unsigned x)
    ensures (result == 3u)
{
    const unsigned m[2][2] = {x, 2u, 3u, 4u};
    return m[0][1];
}

verified unsigned middle_braces(unsigned x)
    ensures (result == 4u)
{
    const P ps[3] = {x, 2u, {3u, 4u}, 5u};
    return ps[2].b;
}

verified unsigned bit_elided(unsigned x)
    ensures (result == x)
{
    const BitsOut o{x, 1u, 2u};
    return o.bits.lo;
}

verified unsigned ordered(unsigned x)
    ensures (true)
{
    const Ordered os[2] = {3u, 1u, 0u, 0u};
    return os[0].a;
}
