// SPEC: EXPR-002
// Refused: `Pair p(x++, x)`, a parenthesized aggregate initialization, whose
// elements this implementation does not take to be evaluated in order as a
// braced list's are, so the read of `x` is not established to follow the
// increment.
// The accepted counterpart is fixtures/nested_effects.cpp.

struct Pair {
    unsigned a;
    unsigned b;
};

verified unsigned parenthesized(unsigned x)
    expects (x < 100u)
    ensures (result == x + x + 1u)
{
    Pair p(x++, x);
    return p.a + p.b;
}

int main() {
    return 0;
}
