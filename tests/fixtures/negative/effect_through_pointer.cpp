// SPEC: EXPR-002, EXPR-020
// Refused: `(*p = 1u)`: a write through a pointer inside an expression.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned through_pointer(unsigned* p)
    expects (writable(p))
    ensures (result == 1u)
{
    unsigned y = (*p = 1u);
    return y;
}

int main() {
    return 0;
}
