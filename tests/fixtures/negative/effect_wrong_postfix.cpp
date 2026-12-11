// SPEC: EXPR-002, EXPR-020
// Refused: `x++` yields the value before the increment, not after.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned claims_after(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned y = x++;
    return y;
}

int main() {
    return 0;
}
