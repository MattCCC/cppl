// SPEC: ARITH-003, ARITH-006
// The square of a value that may be negative is zero at zero, so the sum is
// then `y` itself and not past it. The twin claiming `result >= y` is
// square_offset in fixtures/nonlinear_arithmetic.cpp.
verified int square_offset_past(int x, int y)
    expects (x >= -100 && x <= 70 && y >= 0 && y <= 9)
    ensures (result > y)
{
    return x * x + y;
}

int main() {
    return square_offset_past(1, 0) == 1 ? 0 : 1;
}
