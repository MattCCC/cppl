// SPEC: ARITH-003, ARITH-006
// Each claim is one step past what the ranges give. 100000 * 100000 wraps in
// `unsigned`, so the product is not at least `x`; a square is zero at zero; a
// common factor that may be negative reverses the order; a factor of zero
// makes the product zero; and 1 * 1 is less than 1 + 1. The accepted twins are
// in fixtures/nonlinear_arithmetic.cpp: square, signed_scaled_in_order,
// product_between and product_above_sum.
verified unsigned wrapped_product(unsigned x, unsigned y)
    expects (x >= 1u && x <= 100000u && y >= 1u && y <= 100000u)
    ensures (result >= x)
{
    return x * y;
}

verified int square_above_zero(int x)
    expects (x >= -1000 && x <= 1000)
    ensures (result > 0)
{
    return x * x;
}

verified bool scaled_by_any_sign(int a, int b, int c)
    expects (a >= -100 && a <= b && b <= 100 && c >= -1 && c <= 100)
    ensures (result == (a * c <= b * c) && result)
{
    return a * c <= b * c;
}

verified unsigned product_from_zero(unsigned x, unsigned y)
    expects (x >= 2u && x <= 50u && y <= 50u)
    ensures (result >= 6u)
{
    return x * y;
}

verified int product_at_least_sum(int x, int y)
    expects (x >= 1 && x <= 100 && y >= 1 && y <= 100)
    ensures (result >= x + y)
{
    return x * y;
}

// SPEC: ARITH-007
// The quotient truncates, so twice it is not `x` when `x` is odd; and a
// remainder by a divisor up to 10 may be 9.
verified unsigned halved_exactly(unsigned x)
    expects (x <= 1000u)
    ensures (result * 2u == x)
{
    return x / 2u;
}

verified unsigned bucket_below_nine(unsigned x, unsigned y)
    expects (y >= 1u && y <= 10u)
    ensures (result < 9u)
{
    return x % y;
}

int main() {
    return 0;
}
