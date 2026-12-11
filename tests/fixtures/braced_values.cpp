#include <cstdio>

// A braced list is a value where it initializes, is returned or is assigned
// (C++ [dcl.init.list]): each element in the order written, a member it leaves
// out value-initialized, a member it names by name, and each member owing its
// refinement where the value enters it, and a bit-field owing that it holds
// the value stored into it. The refused twins are
// `negative/braced_*.cpp`, driven by `negative/braced_values.sh`.

type Small = unsigned where (self < 10u);

struct Pair {
    unsigned a;
    unsigned b;
};

struct Quad {
    Pair p;
    unsigned c;
};

struct Held {
    Small s;
    unsigned t;
};

struct Bits {
    unsigned low : 3;
    unsigned high : 5;
};

struct Gapped {
    unsigned a : 4;
    unsigned : 4;
    unsigned b : 4;
};

verified unsigned bump(unsigned& v)
    expects (v < 1000u)
    ensures (result == old(v) && v == old(v) + 1u)
{
    return v++;
}

// Returned whole, written with and without its type.
verified Pair returned(unsigned x)
    expects (x < 100u)
    ensures (result.a == x && result.b == x + 1u)
{
    return {x, x + 1u};
}

verified Pair returned_named(unsigned x)
    expects (x < 100u)
    ensures (result.a == x && result.b == x + 1u)
{
    return Pair{x, x + 1u};
}

// A nested list, and a member left out at zero.
verified Quad returned_nested(unsigned x)
    expects (x < 100u)
    ensures (result.p.a == x && result.p.b == 0u && result.c == 3u)
{
    return {{x}, 3u};
}

// A refined member, owed where the value enters it.
verified Held returned_refined(unsigned x)
    expects (x < 9u)
    ensures (result.s == x && result.t == 1u)
{
    return {x, 1u};
}

verified unsigned refined_sum(unsigned x)
    expects (x < 9u)
    ensures (result == x + 1u)
{
    const Held h = returned_refined(x);
    return h.s + h.t;
}

// Assigned whole, and to a member that is itself a record: each element is
// read before the assignment writes any member.
verified unsigned swapped(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    Pair p{x, x + 1u};
    p = {p.b, p.a};
    return p.a;
}

verified unsigned member_assigned(unsigned x)
    expects (x < 100u)
    ensures (result == x + 5u)
{
    Quad q{{0u, 0u}, 5u};
    q.p = Pair{x, 0u};
    return q.p.a + q.p.b + q.c;
}

// Elements evaluated in the order written, a call's effect included.
verified Pair returned_effects(unsigned x)
    expects (x < 100u)
    ensures (result.a == x && result.b == x + 1u)
{
    unsigned v = x;
    return {bump(v), v};
}

verified unsigned assigned_effects(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    Pair p{0u, 0u};
    p = {x++, x};
    return p.a + p.b;
}

// Members named by designators, those left out at zero.
verified unsigned designated(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    Pair p{.a = x, .b = x + 1u};
    return p.a + p.b;
}

verified unsigned designated_gap(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    Quad q{.c = x};
    return q.p.a + q.p.b + q.c;
}

verified Quad designated_gap_returned(unsigned x)
    expects (x < 100u)
    ensures (result.p.a == 0u && result.p.b == 0u && result.c == x)
{
    return {.c = x};
}

verified Quad designated_returned(unsigned x)
    expects (x < 100u)
    ensures (result.p.a == x && result.p.b == x + 1u && result.c == 2u)
{
    return {.p = {.a = x++, .b = x}, .c = 2u};
}

// A scalar's braced list is its element, or its zero.
verified unsigned scalar(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    unsigned y{};
    bool seen{};
    y = {x++};
    return y + x + (seen ? 1u : 0u);
}

verified unsigned scalar_returned(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    return {x};
}

verified unsigned array_braced(unsigned x)
    expects (x < 100u)
    ensures (result == 1u + x)
{
    unsigned a[3] = {{1u}, x};
    return a[0] + a[1] + a[2];
}

verified Bits bits_returned(unsigned x)
    expects (x < 7u)
    ensures (result.low == x && result.high == x + 1u)
{
    return {x, x + 1u};
}

verified unsigned bits_designated(unsigned x)
    expects (x < 16u)
    ensures (result == x + 3u)
{
    Gapped g{.a = x, .b = 3u};
    return g.a + g.b;
}

int main() {
    const Pair r = returned(3u);
    const Pair n = returned_named(4u);
    const Quad q = returned_nested(5u);
    const Pair e = returned_effects(7u);
    const Quad d = designated_returned(8u);
    const Quad g = designated_gap_returned(17u);
    const Bits bits = bits_returned(3u);
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u %u\n", r.a, r.b, n.a,
                n.b, q.p.a, q.p.b, q.c, refined_sum(6u), swapped(9u), member_assigned(10u), e.a, e.b,
                assigned_effects(11u), designated(12u), designated_gap(13u), d.p.a, d.p.b, d.c, scalar(14u),
                scalar_returned(15u), array_braced(16u), g.p.a, g.p.b, g.c, bits.low, bits.high, bits_designated(4u));
    return 0;
}
