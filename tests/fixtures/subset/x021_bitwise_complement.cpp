// SPEC: CONSTRUCT-021
// RFC 0022, the V1 verified subset: a verified body may use this construct, bitwise complement,
// and it is modeled. Its refused twin is negative/subset/x021_bitwise_complement.cpp.

verified unsigned probe(unsigned x)
    ensures (result == 4294967295u - x)
{
    return ~x;
}

int main() {
    return probe(0u) == ~0u ? 0 : 1;
}
