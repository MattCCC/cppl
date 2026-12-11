// SPEC: CONSTRUCT-002, FLOAT-001, FLOAT-002, FLOAT-004, COVERAGE-012
// RFC 0022, the V1 verified subset: a verified body may use this construct, floating literal,
// and it is modeled where `-ffp-contract=off` establishes `double` as IEC 559 binary64
// (SPEC.md FLOAT-004): the literal is the value Clang rounds it to. Its refused twin is
// negative/subset/x002_floating_literal.cpp.

verified bool probe(double x)
    ensures (result == (x < 1.5))
{
    const double scale = 1.5;
    return x < scale;
}

int main() {
    return probe(1.0) ? 0 : 1;
}
