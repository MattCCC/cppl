// SPEC: EXPR-002, EXPR-020
// An if's condition variable holds the value its initializer yields, the one
// before the increment, so a claim that the taken branch reads the incremented
// value is false. The accepted counterpart is `if_variable` in
// fixtures/nested_effects.cpp.

verified unsigned if_after(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u || x == 0u)
{
    if (unsigned v = x++) {
        return v + 1u;
    }
    return x;
}

int main() {
    return 0;
}
