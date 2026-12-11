// SPEC: EXPR-002, EXPR-020
// Refused: a `do` loop's condition runs where each iteration ends, its
// decrement included, so the loop counts `n`, not `n + 1`.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned do_condition(unsigned n)
    expects (n > 0u && n < 100u)
    ensures (result == n + 1u)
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
