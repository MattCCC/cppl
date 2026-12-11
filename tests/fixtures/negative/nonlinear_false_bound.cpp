// SPEC: ARITH-003
// 99 * 99 is 9801, one past the bound claimed. The twin claiming 9801 is
// product_bounded in fixtures/nonlinear_arithmetic.cpp.
verified unsigned product_bounded_too_tightly(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x * y && result <= 9800u)
{
    return x * y;
}

int main() {
    return static_cast<int>(product_bounded_too_tightly(0u, 0u));
}
