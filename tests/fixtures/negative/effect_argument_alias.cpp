// SPEC: EXPR-002, EXPR-020, EDGECASE-039
// Refused: `first(x++, x)`: the arguments are unsequenced with each other.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned first(unsigned a, unsigned b)
    ensures (result == a + 0u * b)
{
    return a;
}

verified unsigned arguments(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    return first(x++, x);
}

int main() {
    return 0;
}
