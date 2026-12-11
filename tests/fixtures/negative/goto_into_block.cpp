// SPEC: COVERAGE-040
// Refused: a `goto` to a label inside another statement enters that statement
// in its middle, which lowering it from its start never does.
// The accepted counterpart is fixtures/goto.cpp.

verified unsigned inside(unsigned x)
    ensures (result == x + 0u)
{
    unsigned y = x;
    goto middle;
    {
        y = 0u;
middle:
        y = y + 0u;
    }
    return y;
}

int main() {
    return 0;
}
