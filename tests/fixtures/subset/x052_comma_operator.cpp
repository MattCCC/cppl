// SPEC: CONSTRUCT-052
// RFC 0022, the V1 verified subset: a verified body may use this construct, comma operator,
// and it is modeled. Its refused twin is negative/subset/x052_comma_operator.cpp.

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned copy = 0u;
    unsigned step = 0u;
    copy = (step = 1u, step + x);
    return copy;
}

int main() {
    return probe(2u) == 3u ? 0 : 1;
}
