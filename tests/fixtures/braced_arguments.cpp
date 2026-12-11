// A braced list passed for a parameter taken by value or by const reference
// is the object the parameter is initialized with (C++ [dcl.init.list],
// [over.ics.list]): each member is the element in its position, the one a
// designator names, or the one its default member initializer or zero gives;
// the elements are evaluated in order before the call; and a refined member
// owes its predicate where the element enters it.

type Small = unsigned where (self < 10u);

struct Pair {
    unsigned a;
    unsigned b;
};

struct Defaults {
    unsigned a;
    unsigned b = 7u;
    unsigned c;
};

struct Limited {
    Small a;
    unsigned b;
};

struct Outer {
    Pair inner;
    unsigned c;
};

verified unsigned sum(Pair p)
    expects (p.a < 1000u && p.b < 1000u)
    ensures (result == p.a + p.b)
{
    return p.a + p.b;
}

verified unsigned sum_ref(const Pair& p)
    expects (p.a < 1000u && p.b < 1000u)
    ensures (result == p.a + p.b)
{
    return p.a + p.b;
}

verified unsigned total(Defaults d)
    expects (d.a < 1000u && d.b < 1000u && d.c < 1000u)
    ensures (result == d.a + d.b + d.c)
{
    return d.a + d.b + d.c;
}

verified unsigned limited(Limited l)
    expects (l.b < 1000u)
    ensures (result == l.a + l.b)
{
    return l.a + l.b;
}

verified unsigned outer(const Outer& o)
    expects (o.inner.a < 1000u && o.inner.b < 1000u && o.c < 1000u)
    ensures (result == o.inner.a + o.inner.b + o.c)
{
    return o.inner.a + o.inner.b + o.c;
}

verified unsigned next_index(unsigned& i)
    expects (i < 2u)
    ensures (i == old(i) + 1u && result == old(i))
{
    const unsigned was = i;
    ++i;
    return was;
}

verified unsigned by_value(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    return sum({x, x});
}

verified unsigned by_reference(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return sum_ref({x, 1u});
}

verified unsigned left_out(unsigned x)
    expects (x < 100u)
    ensures (result == x + 7u)
{
    return total({x});
}

verified unsigned designated(unsigned x)
    expects (x < 100u)
    ensures (result == x + 9u)
{
    return total({.a = x, .c = 2u});
}

verified unsigned declared(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    unsigned s = sum({x, x});
    s = s + sum_ref({0u, 1u});
    return s;
}

verified unsigned refined_member(unsigned x)
    expects (x < 10u)
    ensures (result == x + 1u)
{
    return limited({x, 1u});
}

verified unsigned nested(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    return outer({{x, x}, 1u});
}

verified unsigned functional(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u)
{
    return sum(Pair{x, 2u});
}

verified unsigned element_call(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned i = 0u;
    return sum({next_index(i), i}) + x;
}

verified unsigned element_effect(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    return sum({x, x++});
}

verified unsigned functional_effect(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    return sum(Pair{x++, x});
}

verified unsigned looped(unsigned x)
    expects (x < 100u)
    ensures (result == 3u)
{
    unsigned n = 0u;
    while (sum({n, 0u}) < 3u)
        invariant (n <= 3u)
        decreases (3u - n)
    {
        n = n + 1u;
    }
    return n;
}

#include <cstdio>

int main() {
    std::printf("%u %u %u %u %u %u %u %u %u %u %u %u\n", by_value(4u), by_reference(4u), left_out(4u), designated(4u),
                declared(4u), refined_member(4u), nested(4u), functional(4u), element_call(4u), element_effect(4u),
                functional_effect(4u), looped(4u));
    return 0;
}
