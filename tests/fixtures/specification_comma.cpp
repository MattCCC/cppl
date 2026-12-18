// SPEC: EXPR-020, ARITH-010, SPECEXPR-002
law must_be_defined(unsigned x)
    expects (x != 0u)
    proves ((1u / x, x) == x);

verified unsigned identity(unsigned x)
    expects (x != 0u)
    ensures ((1u / x, result) == x)
{
    return x;
}

int main() {
    return identity(3u) == 3u ? 0 : 1;
}
