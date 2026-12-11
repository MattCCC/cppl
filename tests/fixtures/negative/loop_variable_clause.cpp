// SPEC: LOOP-001
// An invariant and a measure hold at each iteration's head, before the
// condition variable is declared there, so one naming it is refused by name.
// The accepted counterpart is `while_counted` in fixtures/loop_variables.cpp.

verified unsigned invariant_names(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned n = x;
    while (unsigned v = n)
        invariant (v <= x)
        decreases (n)
    {
        n = v - 1u;
    }
    return n;
}

verified unsigned measure_names(unsigned x)
    expects (x < 100u)
    ensures (result == 0u)
{
    unsigned n = x;
    for (; unsigned v = n;)
        invariant (n <= x)
        decreases (v)
    {
        n = v - 1u;
    }
    return n;
}

int main() {
    return 0;
}
