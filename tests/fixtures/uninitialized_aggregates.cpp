// Structs and arrays declared without an initializer (SPEC.md
// DEFINEDBEHAVIOR-010, STORAGE-004). Default initialization leaves each scalar
// member and element indeterminate, and every read owes that the member or
// element it reads was assigned on the runtime paths that evaluate it: one
// selected by a variable index owes it of whichever element the index
// selects. A default member initializer that is a constant gives its member a
// first value. The refused counterparts are `negative/uninit_*.cpp`, driven by
// `negative/uninitialized_locals.sh`.
#include <array>
#include <cstdio>

struct Pair {
    unsigned a;
    unsigned b;
};

struct Outer {
    Pair inner;
    unsigned c;
};

struct Seeded {
    unsigned a = 1u;
    unsigned b;
    bool ready = true;
};

// Only the member read is assigned.
verified unsigned member(unsigned y)
    ensures (result == y)
{
    Pair p;
    p.a = y;
    return p.a;
}

// The member is read only where it was assigned.
verified unsigned guarded_member(unsigned y)
    ensures (result == (y > 0u ? y : 0u))
{
    Pair p;
    if (y > 0u) {
        p.b = y;
    }
    return y > 0u ? p.b : 0u;
}

// Nested members are tracked one by one.
verified unsigned nested(unsigned y)
    expects (y < 100u)
    ensures (result == y + 1u)
{
    Outer o;
    o.inner.a = y;
    o.c = 1u;
    return o.inner.a + o.c;
}

// A constant index names one element.
verified unsigned element(unsigned y)
    ensures (result == y)
{
    unsigned a[3];
    a[1] = y;
    return a[1];
}

// A write through a variable index assigns the element it selects, and a read
// at the same index reads that one.
verified unsigned selected(unsigned i, unsigned y)
    expects (i < 3u)
    ensures (result == y)
{
    unsigned a[3];
    a[i] = y;
    return a[i];
}

// A read through a variable index owes the elements it may select: here only
// assigned ones.
verified unsigned prefix(unsigned i)
    expects (i < 2u)
    ensures (result == (i == 0u ? 4u : 5u))
{
    unsigned a[3];
    a[0] = 4u;
    a[1] = 5u;
    return i == 0u ? a[0] : a[1];
}

// A loop assigns each element in turn, and its invariant states which by
// reading them where they were assigned.
verified unsigned filled(unsigned i)
    expects (i < 3u)
    ensures (result == 0u)
{
    unsigned a[3];
    for (unsigned k = 0u; k < 3u; ++k)
        invariant (k <= 3u && (k > 0u ==> a[0] == a[0]) && (k > 1u ==> a[1] == a[1]) && (k > 2u ==> a[2] == a[2]))
        decreases (3u - k)
    {
        a[k] = k;
    }
    return a[i] * 0u;
}

// std::array is default-initialized as its element array is.
verified unsigned standard_array(unsigned y)
    ensures (result == y)
{
    std::array<unsigned, 2> a;
    a[0] = y;
    return a[0];
}

// Assigning a whole struct assigns each of its members.
verified unsigned whole(unsigned y)
    expects (y < 100u)
    ensures (result == y + 1u)
{
    Pair p;
    const Pair q{y, y + 1u};
    p = q;
    return p.b;
}

// An element of an array of structs is tracked member by member.
verified unsigned element_member(unsigned y)
    ensures (result == y)
{
    Pair ps[2];
    ps[1].a = y;
    return ps[1].a;
}

// Binding a reference does not read; writing through it assigns the member.
verified unsigned through_reference(unsigned y)
    ensures (result == y)
{
    Pair q;
    unsigned& r = q.b;
    r = y;
    return q.b;
}

// A default member initializer gives its member a first value; the other member
// is indeterminate until assigned.
verified unsigned seeded(unsigned y)
    expects (y < 100u)
    ensures (result == y + 1u)
{
    Seeded s;
    s.b = y;
    return s.ready ? s.a + s.b : 0u;
}

// A member an aggregate initializer leaves out starts at its default member
// initializer, or at zero where it has none.
verified unsigned seeded_left_out(unsigned y)
    ensures (result == y)
{
    Seeded s{y};
    return s.ready ? s.a + s.b : 0u;
}

int main() {
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u %u\n", member(1u), guarded_member(2u), nested(3u), element(4u),
                selected(2u, 5u), prefix(1u), filled(2u), standard_array(6u), whole(7u), element_member(8u),
                through_reference(9u), seeded(10u), seeded_left_out(11u));
    return 0;
}
