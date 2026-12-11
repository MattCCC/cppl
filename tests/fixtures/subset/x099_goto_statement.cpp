// SPEC: CONSTRUCT-099, COVERAGE-040
// RFC 0022, the V1 verified subset: a verified body may use this construct, goto statement,
// and it is modeled. Its refused twin is negative/subset/x099_goto_statement.cpp.

verified unsigned probe(unsigned x)
    ensures (result <= 5u)
{
    unsigned y = x;
    if (y <= 5u) {
        goto done;
    }
    y = 5u;
done:
    return y;
}

int main() {
    return probe(9u) == 5u ? 0 : 1;
}
