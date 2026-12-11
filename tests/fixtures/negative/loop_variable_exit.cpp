// SPEC: LOOP-001
// A loop is left where its condition variable converts to false, so after it
// the count is exactly `x`, and the increment of a `for` runs only after an
// iteration: claims of one more are false. The accepted counterparts are
// `while_counted` and `for_counted` in fixtures/loop_variables.cpp.

verified unsigned while_late(unsigned x)
    expects (x < 100u)
    ensures (result == 1u)
{
    unsigned n = x;
    while (unsigned v = n)
        invariant (n <= x)
        decreases (n)
    {
        n = v - 1u;
    }
    return n;
}

verified unsigned for_late(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned n = x;
    unsigned steps = 0u;
    for (; unsigned v = n; ++steps)
        invariant (n <= x && steps + n == x)
        decreases (n)
    {
        n = v - 1u;
    }
    return steps;
}

int main() {
    return 0;
}
