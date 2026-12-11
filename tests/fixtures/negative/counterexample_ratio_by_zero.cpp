// SPEC: CEX-001
// `y >= 0` admits zero, so `x / y` may divide by zero. The twin with `y > 0` is
// ratio in fixtures/counterexamples.cpp.

verified int ratio_from_zero(int x, int y)
    expects (y >= 0)
    ensures (result == x / y)
{
    return x / y;
}

int main() {
    return ratio_from_zero(6, 3) - 2;
}
