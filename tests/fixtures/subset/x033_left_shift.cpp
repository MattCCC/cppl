// SPEC: CONSTRUCT-033
// RFC 0022, the V1 verified subset: a verified body may use this construct, left shift,
// and it is modeled. Its refused twin is negative/subset/x033_left_shift.cpp.

verified unsigned probe(unsigned x)
    expects (x < 16u)
    ensures (result == x * 2u)
{
    return x << 1;
}

int main() {
    return probe(2u) == 4u ? 0 : 1;
}
