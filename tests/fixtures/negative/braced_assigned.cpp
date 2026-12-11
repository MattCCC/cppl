// SPEC: VERIFIED-022, EXPR-002
// A braced list assigned whole forms every member before the assignment writes
// any, and evaluates its elements in the order written, so a claim that the
// first member read the second's new value, or that an element read before a
// later element's effect saw it, is false. The accepted counterparts are
// `swapped` and `assigned_effects` in fixtures/braced_values.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned swapped_late(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 3u)
{
    Pair p{x, x + 1u};
    p = {p.b, p.a};
    return p.a + p.b + 1u;
}

verified unsigned read_late(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + x + 2u)
{
    Pair p{0u, 0u};
    p = {x, x++};
    return p.a + p.b + x;
}

int main() {
    return 0;
}
