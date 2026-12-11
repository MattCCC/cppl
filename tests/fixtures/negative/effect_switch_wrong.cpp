// SPEC: EXPR-002, EXPR-020
// Refused: `switch (x++)` compares the value `x` held before the increment,
// so `case 3u` is taken and the result is 14, not the 4 a comparison of the
// incremented value would give.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned compares_after(unsigned x)
    expects (x == 3u)
    ensures (result == 4u)
{
    unsigned seen = 0u;
    switch (x++) {
        case 3u:
            seen = 10u;
            break;
        default:
            break;
    }
    return seen + x;
}

int main() {
    return 0;
}
