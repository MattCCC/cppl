// SPEC: EXPR-002, EXPR-020
// Refused: `x++ + x`: the read of `x` is unsequenced with the increment, which is undefined behavior.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned read_beside(unsigned x)
    expects (x < 100u)
    ensures (result == x + x)
{
    unsigned y = x++ + x;
    return y;
}

int main() {
    return 0;
}
