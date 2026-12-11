// SPEC: EXPR-002
// Refused: `--k > k` in a `do` loop's condition: the read of `k` is
// unsequenced with the decrement, which is undefined behavior.
// The accepted counterpart is fixtures/nested_effects.cpp.

verified unsigned do_unsequenced(unsigned n)
    expects (n > 0u && n < 100u)
    ensures (result == n)
{
    unsigned steps = 0u;
    unsigned k = n;
    do
        invariant (k <= n)
        decreases (k)
    {
        ++steps;
    } while (--k > k);
    return steps;
}

int main() {
    return 0;
}
