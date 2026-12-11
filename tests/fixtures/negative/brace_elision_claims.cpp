// SPEC: CONSTRUCT-112, REFINEOBL-002, EXPR-002
// Claims that misread which member an elided element initializes, what a member
// no element reaches holds, or the order of the elements' effects, each refused
// at its own contract; a refined member an elided element does not satisfy; and
// braces left out of a member whose class has a constructor or a base, refused
// by name. The accepted twin is `fixtures/brace_elision.cpp`.
#include <array>

struct Point {
    unsigned x;
    unsigned y = 7u;
};

struct Seg {
    Point a;
    unsigned c;
};

type Small = unsigned where (self < 10u);

struct Digit {
    Small value;
    unsigned weight;
};

struct Number {
    Digit low;
    Digit high;
};

struct Boxed {
    unsigned v;

    Boxed(unsigned x) : v(x) {}
};

struct Boxes {
    Boxed b;
    unsigned c;
};

struct Base {
    unsigned a;
};

struct Derived : Base {
    unsigned b;
};

struct Outer {
    Derived d;
    unsigned c;
};

verified unsigned shifted(unsigned v)
    ensures (result == 2u)
{
    const Seg s{v, 2u};
    return s.c;
}

verified unsigned defaulted(unsigned v)
    ensures (result == 0u)
{
    const Seg s{v};
    return s.a.y;
}

verified unsigned grid(unsigned v)
    ensures (result == 3u)
{
    const unsigned g[2][2] = {v, 2u, 3u};
    return g[1][1];
}

verified unsigned points(unsigned v)
    ensures (result == 0u)
{
    const std::array<Point, 2> ps{v, 2u, 3u};
    return ps[1].y;
}

verified unsigned reordered(unsigned x)
    expects (x < 10u)
    ensures (result == x * 1111u)
{
    unsigned m[2][2] = {x, x++, x, x++};
    return m[0][0] * 1000u + m[0][1] * 100u + m[1][0] * 10u + m[1][1] + 0u * x;
}

verified unsigned digits(unsigned d)
    ensures (result == d)
{
    const Number n{1u, 1u, d, 10u};
    return n.high.value;
}

verified unsigned constructed(unsigned v)
    ensures (result == v)
{
    const Boxes b{v, 2u};
    return b.b.v;
}

verified unsigned based(unsigned v)
    ensures (result == v)
{
    const Outer o{v, 2u, 3u};
    return o.d.a;
}

int main() {
    return static_cast<int>(shifted(1u) + defaulted(1u) + grid(1u) + points(1u) + reordered(1u) + digits(1u) +
                            constructed(1u) + based(1u));
}
