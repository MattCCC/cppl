// SPEC: CONSTRUCT-112, REFINEOBL-002, EXPR-002
// Braces left out of a nested member (C++ [dcl.init.aggr]): an element that is
// neither a braced list nor a value of a class begins the nested member's own
// members, which take as many of the elements that follow as they are, and each
// member no element reaches is value-initialized or takes its default member
// initializer. Every function below is proven; the refused twins are in
// `negative/brace_elision.sh`.
#include <array>
#include <cstdio>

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

struct Holder {
    Seg seg;
    unsigned marks[3];

    verified Holder(unsigned v)
        expects (v < 100u)
        ensures (seg.a.x == v && seg.a.y == 2u && seg.c == 0u && marks[0] == 1u && marks[1] == 0u && marks[2] == 0u)
        : seg{v, 2u}, marks{1u}
    {}
};

struct Grid {
    unsigned cells[2][2];

    verified Grid(unsigned v)
        expects (v < 100u)
        ensures (cells[0][0] == v && cells[0][1] == 2u && cells[1][0] == 3u && cells[1][1] == 0u)
        : cells{v, 2u, 3u}
    {}
};

verified unsigned elided_local(unsigned v)
    expects (v < 100u)
    ensures (result == v * 100u + 2u * 10u)
{
    const Seg s{v, 2u};
    return s.a.x * 100u + s.a.y * 10u + s.c;
}

verified unsigned left_out(unsigned v)
    expects (v < 100u)
    ensures (result == v * 100u + 7u * 10u)
{
    const Seg s{v};
    return s.a.x * 100u + s.a.y * 10u + s.c;
}

verified unsigned local_grid(unsigned v)
    expects (v < 100u)
    ensures (result == v * 1000u + 200u + 30u)
{
    const unsigned g[2][2] = {v, 2u, 3u};
    return g[0][0] * 1000u + g[0][1] * 100u + g[1][0] * 10u + g[1][1];
}

verified unsigned points(unsigned v)
    expects (v < 100u)
    ensures (result == v + 2u + 3u + 7u)
{
    const std::array<Point, 2> ps{v, 2u, 3u};
    return ps[0].x + ps[0].y + ps[1].x + ps[1].y;
}

verified unsigned holder_sum(unsigned v)
    expects (v < 100u)
    ensures (result == v * 1000u + 200u + 1u)
{
    const Holder h(v);
    return h.seg.a.x * 1000u + h.seg.a.y * 100u + h.seg.c * 10u + h.marks[0] + h.marks[1] + h.marks[2];
}

verified unsigned grid_sum(unsigned v)
    expects (v < 100u)
    ensures (result == v * 1000u + 200u + 30u)
{
    const Grid g(v);
    return g.cells[0][0] * 1000u + g.cells[0][1] * 100u + g.cells[1][0] * 10u + g.cells[1][1];
}

verified Seg returned(unsigned v)
    ensures (result.a.x == v && result.a.y == 2u && result.c == 3u)
{
    return {v, 2u, 3u};
}

verified unsigned assigned(unsigned v)
    expects (v < 100u)
    ensures (result == v * 100u + 2u * 10u + 3u)
{
    Seg s{0u, 0u, 0u};
    s = {v, 2u, 3u};
    return s.a.x * 100u + s.a.y * 10u + s.c;
}

// The elements are evaluated in the order they are written, each before the
// next, whichever member it initializes.
verified unsigned ordered(unsigned x)
    expects (x < 10u)
    ensures (result == x * 10101u)
{
    Seg s{x, x, x++};
    return s.a.x * 10000u + s.a.y * 100u + s.c;
}

// A refined member owes its predicate where an elided element enters it.
verified unsigned digits(unsigned d)
    expects (d < 10u)
    ensures (result == d * 10u + 1u)
{
    const Number n{1u, 1u, d, 10u};
    return n.high.value * n.high.weight + n.low.value * n.low.weight;
}

int main() {
    std::printf("%u %u %u %u\n", elided_local(3u), left_out(3u), local_grid(4u), points(4u));
    std::printf("%u %u %u %u %u %u\n", holder_sum(3u), grid_sum(4u), returned(5u).c, assigned(4u), ordered(2u),
                digits(6u));
    return 0;
}
