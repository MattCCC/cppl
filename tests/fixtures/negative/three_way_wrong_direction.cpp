// SPEC: CONSTRUCT-044, COVERAGE-017
// Refused: `0 < (a <=> b)` holds when `a > b`, not when `a < b`.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

verified bool zero_first(int a, int b)
    ensures (result == (a < b))
{
    return 0 < (a <=> b);
}

int main() {
    return 0;
}
