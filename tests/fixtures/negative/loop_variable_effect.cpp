// SPEC: LOOP-001, EXPR-002
// The condition variable's initializer runs at every head, the one that leaves
// the loop included, so its decrement happens once more than the iterations: a
// claim that the counter ends where the last iteration left it is false. The
// accepted counterpart is `while_effect` in fixtures/loop_variables.cpp.

verified unsigned counter_after(unsigned x)
    expects (x < 100u && x > 0u)
    ensures (result == 0u)
{
    unsigned n = x;
    while (unsigned v = n--)
        invariant (n <= x)
        decreases (n + 1u)
    {
        if (v == 1u) {
            n = 0u;
        }
    }
    return n;
}

int main() {
    return 0;
}
