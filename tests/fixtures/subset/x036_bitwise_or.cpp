// SPEC: CONSTRUCT-036
// RFC 0022, the V1 verified subset: a verified body may use this construct, bitwise or,
// and it is modeled. Its refused twin is negative/subset/x036_bitwise_or.cpp.

verified unsigned probe(unsigned x)
    ensures (result >= 1u)
{
    return x | 1u;
}

int main() {
    return probe(2u) == 3u ? 0 : 1;
}
