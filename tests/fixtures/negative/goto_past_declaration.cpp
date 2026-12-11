// SPEC: COVERAGE-040, DEFINEDBEHAVIOR-010
// Refused: a `goto` past the declaration of a local with no initializer, into
// its scope, which C++ allows; the local stands there without its declaration
// having run.
// The accepted counterpart is fixtures/goto.cpp.

verified unsigned past(unsigned x)
    ensures (result == 3u)
{
    goto done;
    unsigned y;
done:
    y = 3u;
    return y + 0u * x;
}

int main() {
    return 0;
}
