// SPEC: CONSTRUCT-044
// Refused: a class's defaulted `operator<=>` is a call, not the built-in
// comparison of two values, so what it orders by is not modeled.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

struct Point {
    int x;
    int y;
    auto operator<=>(const Point&) const = default;
};

verified bool before(int a, int b)
    ensures (result == (a < b))
{
    Point p{a, 0};
    Point q{b, 0};
    return (p <=> q) < 0;
}

int main() {
    return 0;
}
