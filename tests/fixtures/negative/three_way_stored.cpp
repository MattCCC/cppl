// SPEC: CONSTRUCT-044
// Refused: an ordering stored in a local is a value of a class type this
// implementation does not model; only `<=>` tested where it stands is.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

verified bool stored(int a, int b)
    ensures (result == (a < b))
{
    auto order = a <=> b;
    return order < 0;
}

int main() {
    return 0;
}
