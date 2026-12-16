// SPEC: CONSTRUCT-044
// Refused: a three-way comparison of floating-point values, compiled with
// options under which floating-point values are not modeled (FLOAT-004).
// The accepted counterpart is fixtures/floating_forms.cpp.
#include <compare>

verified bool smaller(int a)
    ensures (result)
{
    return (1.0 <=> 2.0) < 0 || a == a;
}

int main() {
    return 0;
}
