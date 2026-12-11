// SPEC: EXPR-002, EXPR-020
// A switch's condition variable holds the value its initializer yields, the
// one before the increment, so a claim that the dispatch reads the incremented
// value is false. The accepted counterpart is `switch_variable` in
// fixtures/nested_effects.cpp.

verified unsigned switch_after(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u)
{
    switch (unsigned v = x++) {
        case 0u:
            return 1u;
        default:
            return v + 1u;
    }
}

int main() {
    return 0;
}
