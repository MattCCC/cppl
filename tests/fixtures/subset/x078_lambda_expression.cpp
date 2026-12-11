// SPEC: CONSTRUCT-078, COVERAGE-071
// RFC 0022, the V1 verified subset: a verified body may use this construct, a lambda
// expression, and it is modeled. Its refused twin is negative/subset/x078_lambda_expression.cpp.

verified unsigned probe(unsigned x)
    expects (x < 1000u)
    ensures (result == x + 1u)
{
    unsigned base = x;
    auto next = [base](unsigned step) {
        return base + step;
    };
    base = 0u;
    return next(1u);
}

int main() {
    return probe(2u) == 3u ? 0 : 1;
}
