// SPEC: EXPR-002, EXPR-020
// Refused: `(x = 1u) + (x = 2u)`: two unsequenced writes of `x`, which is undefined behavior.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned written_twice(unsigned x)
    ensures (result == 3u)
{
    unsigned y = (x = 1u) + (x = 2u);
    return y;
}

int main() {
    return 0;
}
