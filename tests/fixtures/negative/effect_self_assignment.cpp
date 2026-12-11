// SPEC: EXPR-002, EXPR-020
// Refused: `x = x++`: two writes of `x` in one full-expression.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned self_assigned(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    x = x++;
    return x;
}

int main() {
    return 0;
}
