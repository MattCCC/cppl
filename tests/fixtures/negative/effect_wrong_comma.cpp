// SPEC: EXPR-002, EXPR-020
// Refused: the comma yields its right operand, evaluated after the left's increment.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned claims_before(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned y = (x++, x + 1u);
    return y;
}

int main() {
    return 0;
}
