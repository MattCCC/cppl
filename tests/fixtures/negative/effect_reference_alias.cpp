// SPEC: EXPR-002, EXPR-020
// Refused: `r++ + x`: `r` names `x`, so the read and the increment are of one object.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned through_alias(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    unsigned& r = x;
    unsigned y = r++ + x;
    return y;
}

int main() {
    return 0;
}
