// SPEC: CEX-001
// `y` has no upper bound, so `x + y` may pass INT_MAX. The twin with both
// operands bounded is sum_of_small in fixtures/counterexamples.cpp.

verified int sum_past_bound(int x, int y)
    expects (x >= 0 && x <= 1000000 && y >= 0)
    ensures (result == x + y)
{
    return x + y;
}

int main() {
    return sum_past_bound(1, 2) - 3;
}
