// SPEC: CONSTRUCT-052, COVERAGE-019
// RFC 0022: the refused twin of subset/x052_comma_operator.cpp (comma operator), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned copy = 0u;
    unsigned step = 0u;
    copy = (step = 2u, step + x);
    return copy;
}

int main() { return probe(2u) == 3u ? 0 : 1; }
