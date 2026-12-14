// SPEC: CONSTRUCT-101, COVERAGE-041
// RFC 0022, the V1 verified subset: a verified body may use this construct, try block,
// and it is modeled. Its refused twin is negative/subset/x101_try_block.cpp.

verified unsigned probe(unsigned x)
    ensures (result <= 1000u)
{
    try {
        if (x > 1000u) {
            throw 1;
        }
        return x;
    } catch (...) {
        return 1000u;
    }
}

int main() {
    return probe(2u) == 2u && probe(2000u) == 1000u ? 0 : 1;
}
