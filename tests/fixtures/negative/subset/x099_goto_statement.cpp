// SPEC: CONSTRUCT-099, COVERAGE-040, EDGECASE-089
// RFC 0022: the refused twin of subset/x099_goto_statement.cpp (goto statement), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    ensures (result == 5u)
{
    unsigned y = x;
    if (y <= 5u) {
        goto done;
    }
    y = 5u;
done:
    return y;
}

int main() {
    return probe(9u) == 5u ? 0 : 1;
}
