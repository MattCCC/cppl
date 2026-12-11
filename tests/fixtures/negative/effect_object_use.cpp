// SPEC: EXPR-002, EXPR-020
// Refused: `(x = 1u) = 2u`: the assignment's result is the object, assigned again, not a value.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned reassigned(unsigned x)
    ensures (result == 2u)
{
    (x = 1u) = 2u;
    return x;
}

int main() {
    return 0;
}
