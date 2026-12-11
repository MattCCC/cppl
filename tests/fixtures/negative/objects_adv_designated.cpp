// SPEC: REFINEOBL-002, REFINE-055, CONTRACT-011, CLASS-004
// From C++20, a designated initializer names the members it gives a value;
// every other member takes its default member initializer or its zero. A
// refined member a designated list leaves out owes its refinement of its own
// class's default member initializers, and a braced mem-initializer that
// designates its second member leaves the first at its zero, not at the value
// designated. Each claim is false, so each is refused; the accepted twin is
// `fixtures/objects_adversarial.cpp`.
struct Wrong {
    unsigned a = 5u;
    unsigned b = 0u;
};

type WrongOrdered = Wrong where (self.a <= self.b);

struct Nested {
    WrongOrdered w;
    unsigned c;
};

verified unsigned wrong_gap(WrongOrdered o)
    ensures (result <= o.b)
{
    return o.b - o.a;
}

verified unsigned designated()
    ensures (result == 0u)
{
    Nested n{.c = 1u};
    return wrong_gap(n.w);
}

struct Point {
    unsigned x;
    unsigned y = 7u;
};

struct Designated {
    Point from;

    verified Designated(unsigned start)
        expects (start < 100u)
        ensures (from.x == start && from.y == 7u) : from{.y = start} {}
};

int main() {
    return 0;
}
