// SPEC: CONSTRUCT-101, COVERAGE-041
// RFC 0022: the refused twin of subset/x101_try_block.cpp (try block), the same
// program with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    ensures (result <= 1000u)
{
    try {
        if (x > 1000u) {
            throw 1;
        }
        return x;
    } catch (...) {
        return 1001u;
    }
}

int main() {
    return probe(2u) == 2u && probe(2000u) == 1001u ? 0 : 1;
}
