// SPEC: EXPR-002, EXPR-020
// Refused: `x++` on an `int` owes that the increment does not overflow.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified int incremented(int x)
    ensures (result == x)
{
    int y = x++;
    return y;
}

int main() {
    return 0;
}
