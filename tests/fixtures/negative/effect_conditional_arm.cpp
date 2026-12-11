// SPEC: EXPR-002, EXPR-020
// Refused: `c ? x++ : x`: the increment is evaluated only on one arm.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned arm(unsigned x, bool c)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned y = c ? x++ : x;
    return y;
}

int main() {
    return 0;
}
