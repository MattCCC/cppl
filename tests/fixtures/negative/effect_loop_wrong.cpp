// SPEC: EXPR-002, EXPR-020
// Refused: the condition's decrement runs once more than the body, so the
// loop counts `n`, not `n + 1`.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned counts_one_more(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned steps = 0u;
    unsigned k = n;
    while (k-- > 0u)
        invariant (steps + k == n && k <= n)
        decreases (k)
    {
        ++steps;
    }
    return steps;
}

int main() {
    return 0;
}
