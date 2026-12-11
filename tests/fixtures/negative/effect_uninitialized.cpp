// SPEC: EXPR-002, EXPR-020
// Refused: `x++` reads `x`, which nothing assigned.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned unassigned_increment()
    ensures (result == 0u)
{
    unsigned x;
    unsigned y = x++;
    return 0u * y;
}

int main() {
    return 0;
}
