// SPEC: EXPR-002, EDGECASE-040, EDGECASE-041
// Refused: `Pair p{x++, x}`: C++ evaluates a braced list's elements left to
// right, in the order of the members they initialize, but this implementation
// does not establish that order where one element writes what another reads,
// and refuses rather than assume one.
// The accepted counterpart is fixtures/nested_effects.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned listed(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    Pair p{x++, x};
    return p.a + p.b;
}

int main() {
    return 0;
}
