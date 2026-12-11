// SPEC: CONSTRUCT-044
// Refused: an ordering compared with `nullptr`, which the library's parameter
// type may accept, is not a test against literal 0.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

verified bool nulled(int a, int b)
    ensures (result == (a < b))
{
    return (a <=> b) < nullptr;
}

int main() {
    return 0;
}
