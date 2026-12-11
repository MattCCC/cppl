// SPEC: CONSTRUCT-044
// Refused: a three-way comparison of two pointers orders addresses, which
// are not modeled.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

verified bool earlier(int a)
    ensures (result)
{
    int values[2] = {a, a};
    return (&values[0] <=> &values[1]) < 0;
}

int main() {
    return 0;
}
