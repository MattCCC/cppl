// SPEC: EDGECASE-089
// A label on an expression statement: the statement runs on the path the
// jump takes as on the path that falls into it, so a claim that it is skipped
// is false. The accepted counterpart is `labelled` in fixtures/goto.cpp.

verified unsigned labelled_once(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    if (x > 50u) {
        goto bump;
    }
    x = x + 1u;
    x = x - 1u;
bump:
    x++;
    return x + 1u;
}

int main() {
    return 0;
}
