// SPEC: CONSTRUCT-035
// RFC 0022, the V1 verified subset: a verified body may use this construct, bitwise and,
// and it is modeled. Its refused twin is negative/subset/x035_bitwise_and.cpp.

verified unsigned probe(unsigned x)
    ensures (result <= 1u)
{
    return x & 1u;
}

int main() {
    return probe(3u) == 1u ? 0 : 1;
}
