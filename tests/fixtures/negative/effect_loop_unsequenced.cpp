// SPEC: EXPR-002
// Refused: `k-- > k` in a loop's condition: the read of `k` is unsequenced with
// the decrement, which is undefined behavior.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned unsequenced_condition(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned steps = 0u;
    unsigned k = n;
    while (k-- > k)
        invariant (k <= n)
        decreases (k)
    {
        ++steps;
    }
    return steps;
}

int main() {
    return 0;
}
