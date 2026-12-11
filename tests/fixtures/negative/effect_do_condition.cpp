// SPEC: EXPR-002
// Refused: a side effect in a `do` loop's condition, which is evaluated where
// the body ends and is not lowered with its effects.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned do_condition(unsigned n)
    expects (n > 0u && n < 100u)
    ensures (result == n)
{
    unsigned steps = 0u;
    unsigned k = n;
    do
        invariant (steps + k == n && k <= n && k > 0u)
        decreases (k)
    {
        ++steps;
    } while (--k > 0u);
    return steps;
}

int main() {
    return 0;
}
