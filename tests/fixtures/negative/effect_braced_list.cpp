// SPEC: EXPR-002, EXPR-020, EDGECASE-040, EDGECASE-041
// Refused: `Pair p{x++, x}` evaluates its elements in order, so the second
// reads `x` after the first's increment; claiming both read the value before
// is false.
// The accepted counterpart is fixtures/nested_effects.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned listed(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    Pair p{x++, x};
    return p.a + p.b;
}

int main() {
    return 0;
}
