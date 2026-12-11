// SPEC: CONSTRUCT-044, COVERAGE-017
// Refused: `(a <=> b) <= 0` holds when `a <= b`, which includes `a == b`, so
// it is not `a < b`.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

verified bool at_most(int a, int b)
    ensures (result == (a < b))
{
    return (a <=> b) <= 0;
}

int main() {
    return 0;
}
