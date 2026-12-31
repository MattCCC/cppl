// Products of unknowns, squares, and division by a positive divisor (SPEC.md
// 29; KERNEL.md 12).
//
// The kernel's arithmetic reads `x * y` as one opaque value of its type, so
// nothing linear relates it to `x` and `y`. Every bound below is proven from
// lemmas the automation builds and the kernel checks: monotonicity of a
// product over a bounded range, proven by unsigned induction, and from it the
// bounds of a product of two ranges, of a square, and of a product with a
// common nonnegative factor. A signed product's definedness is shown by
// rewriting each operand through the narrowest type its proven range fits.
// Each function is the accepted twin of a false or undefined claim in
// tests/fixtures/negative/nonlinear_*.cpp, refused by
// tests/negative/nonlinear_arithmetic.sh. `main` runs every function and checks
// what it computes.

// ---- products of two ranges --------------------------------------------------

// SPEC: ARITH-003
verified unsigned product_bounded(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result == x * y && result <= 9801u)
{
    return x * y;
}

verified unsigned product_between(unsigned x, unsigned y)
    expects (x >= 2u && x <= 50u && y >= 3u && y <= 50u)
    ensures (result >= 6u && result <= 2500u)
{
    return x * y;
}

verified unsigned area(unsigned width, unsigned height)
    expects (width <= 1000u && height <= 1000u)
    ensures (result == width * height && result <= 1000000u)
{
    return width * height;
}

// A callee's bounded result is a factor like any other.
verified unsigned volume(unsigned width, unsigned height, unsigned depth)
    expects (width <= 1000u && height <= 1000u && depth <= 1000u)
    ensures (result <= 1000000000u)
{
    return area(width, height) * depth;
}

// (x - 1) * (y - 1) >= 0, which no interval bound alone gives.
verified unsigned product_above_sum(unsigned x, unsigned y)
    expects (x >= 1u && x <= 100u && y >= 1u && y <= 100u)
    ensures (result + 1u >= x + y)
{
    return x * y;
}

// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
verified int signed_product(int x, int y)
    expects (x >= -100 && x <= 100 && y >= -50 && y <= 50)
    ensures (result == x * y && result >= -5000 && result <= 5000)
{
    return x * y;
}

verified int opposite_signs(int x, int y)
    expects (x >= -100 && x <= -1 && y >= 1 && y <= 100)
    ensures (result >= -10000 && result <= -1)
{
    return x * y;
}

verified long long wide_product(long long x, long long y)
    expects (x >= -1000000000LL && x <= 1000000000LL && y >= -1000000000LL && y <= 1000000000LL)
    ensures (result >= -1000000000000000000LL && result <= 1000000000000000000LL)
{
    return x * y;
}

// The widest symmetric range whose products fit `int`: each case of the two
// signs bounds the product by the corner its ranges give.
verified int widest_product(int x, int y)
    expects (x >= -46340 && x <= 46340 && y >= -46340 && y <= 46340)
    ensures (result == x * y && result >= -2147395600 && result <= 2147395600)
{
    return x * y;
}

// SPEC: ARITH-006. Each corner fits, even though twice this range times
// an endpoint would overflow the signed type.
verified long long wide_corners(long long a, long long b)
    expects (a >= -3037000499LL && a <= 3037000499LL && b >= -3037000499LL && b <= 3037000499LL)
    ensures (-9223372030926249001LL <= result && 9223372030926249001LL >= result)
{
    return b * a;
}

// ---- squares and products of three -----------------------------------------

verified int square(int x)
    expects (x >= -1000 && x <= 1000)
    ensures (result >= 0 && result <= 1000000)
{
    return x * x;
}

verified unsigned square_unsigned(unsigned x)
    expects (x <= 65535u)
    ensures (result <= 4294836225u)
{
    return x * x;
}

// A square inside a sum keeps the range of a square: none of it is below zero,
// though the product of its operand's range with itself reaches there.
verified int square_offset(int x, int y)
    expects (x >= -100 && x <= 70 && y >= 0 && y <= 9)
    ensures (result >= y && result <= 10009)
{
    return x * x + y;
}

verified unsigned cube(unsigned x)
    expects (x <= 100u)
    ensures (result <= 1000000u)
{
    return x * x * x;
}

verified int triple(int x, int y, int z)
    expects (x >= -10 && x <= 10 && y >= -10 && y <= 10 && z >= -10 && z <= 10)
    ensures (result >= -1000 && result <= 1000)
{
    return x * y * z;
}

// ---- monotonicity in a nonnegative factor ------------------------------------

verified bool scaled_in_order(unsigned a, unsigned b, unsigned c)
    expects (a <= b && b <= 100u && c <= 100u)
    ensures (result == (a * c <= b * c) && result)
{
    return a * c <= b * c;
}

verified bool signed_scaled_in_order(int a, int b, int c)
    expects (a >= -100 && a <= b && b <= 100 && c >= 0 && c <= 100)
    ensures (result == (a * c <= b * c) && result)
{
    return a * c <= b * c;
}

// ---- multiplication by a constant --------------------------------------------

verified unsigned hundredfold(unsigned x, unsigned y)
    expects (x < 100u && y < 100u)
    ensures (result <= 980100u)
{
    return 100u * x * y;
}

// ---- bounds the path establishes otherwise -----------------------------------

// A refinement, a guard and a loop invariant bound a factor as a precondition
// does.
type Small = int where (self >= -1000 && self <= 1000);

verified int square_small(Small x)
    ensures (result >= 0 && result <= 1000000)
{
    return x * x;
}

verified unsigned guarded_product(unsigned x, unsigned y)
    ensures (result <= 998001u)
{
    if (x < 1000u && y < 1000u) {
        return x * y;
    }
    return 0u;
}

verified int last_square(int n)
    expects (n >= 0 && n <= 1000)
    ensures (result >= 0 && result <= 998001)
{
    int last = 0;
    for (int i = 0; i < n; ++i)
        invariant (0 <= i && i <= n && last >= 0 && last <= 998001)
        decreases (static_cast<unsigned>(n - i))
    {
        last = i * i;
    }
    return last;
}

// ---- division and remainder by a positive divisor ----------------------------

// SPEC: ARITH-007, DEFINEDBEHAVIOR-002
verified unsigned halved(unsigned x)
    expects (x <= 1000u)
    ensures (result <= 500u && result * 2u <= x)
{
    return x / 2u;
}

verified int quartered(int x)
    expects (x >= -100 && x <= 100)
    ensures (result >= -25 && result <= 25)
{
    return x / 4;
}

verified unsigned bucket(unsigned x, unsigned y)
    expects (y >= 1u && y <= 10u)
    ensures (result < y && result < 10u && result <= x)
{
    return x % y;
}

int main() {
    int failures = 0;
    const auto check = [&failures](bool holds) {
        failures += holds ? 0 : 1;
    };
    check(product_bounded(99u, 99u) == 9801u);
    check(product_between(2u, 3u) == 6u);
    check(area(1000u, 1000u) == 1000000u);
    check(volume(1000u, 1000u, 1000u) == 1000000000u);
    check(product_above_sum(1u, 100u) == 100u);
    check(signed_product(-100, 50) == -5000);
    check(opposite_signs(-100, 100) == -10000);
    check(wide_product(-1000000000LL, 1000000000LL) == -1000000000000000000LL);
    check(widest_product(-46340, 46340) == -2147395600);
    check(widest_product(-46340, -46340) == 2147395600);
    check(widest_product(46340, 0) == 0);
    check(wide_corners(3037000499LL, 3037000499LL) == 9223372030926249001LL);
    check(wide_corners(3037000499LL, -3037000499LL) == -9223372030926249001LL);
    check(square(-1000) == 1000000);
    check(square_unsigned(65535u) == 4294836225u);
    check(square_offset(-100, 9) == 10009);
    check(square_offset(0, 3) == 3);
    check(cube(100u) == 1000000u);
    check(triple(-10, 10, 10) == -1000);
    check(scaled_in_order(3u, 7u, 5u));
    check(signed_scaled_in_order(-4, 6, 9));
    check(hundredfold(99u, 99u) == 980100u);
    check(square_small(-1000) == 1000000);
    check(guarded_product(999u, 999u) == 998001u);
    check(guarded_product(1000u, 2u) == 0u);
    check(last_square(1000) == 998001);
    check(halved(1000u) == 500u);
    check(quartered(-99) == -24);
    check(bucket(1234567u, 10u) == 7u);
    return failures;
}
