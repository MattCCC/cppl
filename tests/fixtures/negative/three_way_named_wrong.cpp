// SPEC: CONSTRUCT-044, COVERAGE-017
// Refused: `std::is_gteq` holds when `a >= b`, not when `a > b`.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

verified bool named_gteq(int a, int b)
    ensures (result == (a > b))
{
    return std::is_gteq(a <=> b);
}

int main() {
    return 0;
}
