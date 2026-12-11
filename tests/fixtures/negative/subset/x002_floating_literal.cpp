// SPEC: CONSTRUCT-002, FLOAT-001, FLOAT-002, COVERAGE-012, EDGECASE-025, EDGECASE-026, EDGECASE-027
// RFC 0022: the refused twin of subset/x002_floating_literal.cpp (floating literal), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

verified bool probe(double x)
    ensures (result == (x < 2.5))
{
    const double scale = 1.5;
    return x < scale;
}

int main() { return probe(1.0) ? 0 : 1; }
