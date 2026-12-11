// SPEC: EDGECASE-089, COVERAGE-040
// Refused: at a label reached by a `goto` and by falling through, only what
// holds on both paths holds. `y` is 10 on the path that falls through, and `x`
// on the one that jumps.
// The accepted counterpart is fixtures/goto.cpp.

verified unsigned joined(unsigned x)
    ensures (result == 10u)
{
    unsigned y = x;
    if (x > 5u) {
        goto done;
    }
    y = 10u;
done:
    return y;
}

int main() {
    return 0;
}
