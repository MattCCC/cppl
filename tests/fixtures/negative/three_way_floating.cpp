// SPEC: CONSTRUCT-044
// Refused: a three-way comparison of floating-point values yields a
// `std::partial_ordering`, and floating-point values are not modeled.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

verified bool smaller(int a)
    ensures (result)
{
    return (1.0 <=> 2.0) < 0 || a == a;
}

int main() {
    return 0;
}
