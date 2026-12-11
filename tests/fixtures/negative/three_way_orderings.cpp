// SPEC: CONSTRUCT-044
// Refused: two orderings compared with each other: an ordering is tested only
// against literal 0.
// The accepted counterpart is fixtures/three_way.cpp.
#include <compare>

verified bool same_order(int a, int b, int c, int d)
    ensures (result == ((a < b && c < d) || (a == b && c == d) || (a > b && c > d)))
{
    return (a <=> b) == (c <=> d);
}

int main() {
    return 0;
}
