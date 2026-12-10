// SPEC: CONSTRUCT-103
// RFC 0022, the V1 verified subset: a verified body may use this construct, throw expression,
// and it is modeled. Its refused twin is negative/subset/x103_throw_expression.cpp.

verified unsigned probe(unsigned x)
    ensures (result <= 1000u)
{
    if (x > 1000u) {
        throw 1;
    }
    return x;
}

int main() {
    return probe(2u) == 2u ? 0 : 1;
}
