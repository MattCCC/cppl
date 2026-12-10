// SPEC: CONSTRUCT-034
// RFC 0022, the V1 verified subset: a verified body may use this construct, right shift,
// and it is modeled. Its refused twin is negative/subset/x034_right_shift.cpp.

verified unsigned probe(unsigned x)
    ensures (result == x / 2u)
{
    return x >> 1;
}

int main() {
    return probe(4u) == 2u ? 0 : 1;
}
