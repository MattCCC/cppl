// SPEC: EXPR-002, EXPR-020
// Refused: `(a[i] = 1u)` owes the index its bound.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned unbounded(unsigned i)
    ensures (result == 1u)
{
    unsigned a[4] = {0u, 0u, 0u, 0u};
    unsigned y = (a[i] = 1u);
    return y;
}

int main() {
    return 0;
}
