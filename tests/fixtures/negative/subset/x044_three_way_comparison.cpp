// SPEC: CONSTRUCT-044, COVERAGE-017
// RFC 0022: the refused twin of subset/x044_three_way_comparison.cpp
// (three-way comparison), the same program with one thing changed, so the
// construct is shown modeled rather than passed over.

#include <compare>

verified unsigned probe(unsigned a, unsigned b)
    ensures ((a < b && result == 1u) || (a >= b && result == 0u))
{
    if ((a <=> b) <= 0) {
        return 1u;
    }
    return 0u;
}

int main() { return probe(1u, 2u) == 1u ? 0 : 1; }
