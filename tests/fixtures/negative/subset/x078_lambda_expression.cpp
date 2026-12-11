// SPEC: CONSTRUCT-078, COVERAGE-071
// RFC 0022: the refused twin of subset/x078_lambda_expression.cpp (lambda expression), the
// same program with one thing changed, so the construct is shown modeled rather than
// passed over: the copy the lambda captured is claimed to see the write made after it.

verified unsigned probe(unsigned x)
    expects (x < 1000u)
    ensures (result == 1u)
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
