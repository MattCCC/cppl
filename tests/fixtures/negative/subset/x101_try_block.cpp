// SPEC: CONSTRUCT-101, COVERAGE-041
// RFC 0022, the V1 verified subset: a verified body that uses this construct,
// try block, is refused.

verified unsigned probe(unsigned x)
    ensures (result == x)
{
    try {
        return x;
    } catch (...) {
        return x;
    }
}

int main() { return probe(2u) == 2u ? 0 : 1; }
