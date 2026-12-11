// SPEC: EXPR-002, EXPR-020
// Refused: the first element of `{x, x++}` is evaluated before the second's
// increment, so it holds `x`, not `x + 1`.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned listed_after(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned a[2] = {x, x++};
    return a[0];
}

int main() {
    return 0;
}
