// SPEC: COVERAGE-040, LOOP-001
// Refused: a `goto` to a label before it forms a loop, and that loop states no
// invariant to reason about its iterations by.
// The accepted counterpart is fixtures/goto.cpp.

verified unsigned again(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
top:
    if (i < n) {
        ++i;
        goto top;
    }
    return i;
}

int main() {
    return 0;
}
