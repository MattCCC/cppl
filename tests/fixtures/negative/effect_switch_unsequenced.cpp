// SPEC: EXPR-002
// Refused: `x++ + x` as a `switch` condition: the read of `x` is unsequenced
// with the increment, which is undefined behavior.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned switch_unsequenced(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    unsigned seen = 0u;
    switch (x++ + x) {
        case 0u:
            seen = 1u;
            break;
        default:
            seen = 1u;
            break;
    }
    return seen;
}

int main() {
    return 0;
}
