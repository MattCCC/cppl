// SPEC: EXPR-002, EXPR-020
// Refused: `(x = 1u, 0u) + x`: the comma sequences its own operands, not the read of `x` beside it.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned beside_comma(unsigned x)
    ensures (result == 1u)
{
    unsigned y = (x = 1u, 0u) + x;
    return y;
}

int main() {
    return 0;
}
