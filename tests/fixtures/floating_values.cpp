// SPEC: FLOAT-001, FLOAT-002, FLOAT-003, FLOAT-004, COVERAGE-012, EDGECASE-025, EDGECASE-026
// `float` and `double` as IEC 559 binary32 and binary64, on a target whose
// options are established to evaluate them so: compiled with
// `-ffp-contract=off` and nothing that relaxes IEEE 754 (SPEC.md FLOAT-004).
// Literals, arithmetic, updates, conversions and comparisons are the core's
// float operations, each rounded as the target rounds it and never read as a
// real number (FLOAT-002): 0.1 + 0.2 is not 0.3 in binary64 and is in
// binary32, and half the least subnormal rounds to +0. What C++ leaves
// undefined of each operation is owed (FLOAT-003) and decided by the kernel's
// own evaluation on literal operands; an order, and an operation on unknowns
// that literal bounds make defined, is proven from rows of the kernel's float
// lemma table. Each claim is reported resting on the default
// floating-point environment, in its contract or body or through a call. The
// refused counterparts are driven by `negative/floating_values.sh`.

#include <cstdio>

// Rounding to nearest: neither sum is exact, and only the binary32 one rounds
// to the value its literal names.
verified bool tenths_double()
    ensures (!result)
{
    return 0.1 + 0.2 == 0.3;
}

verified bool tenths_float()
    ensures (result)
{
    return 0.1f + 0.2f == 0.3f;
}

// Precision: binary32 holds 24 bits, so 2^24 + 1 is a tie, rounded to even.
verified float past_precision()
    ensures (result == 16777216.0f)
{
    float x = 16777216.0f;
    x += 1.0f;
    return x;
}

// Signed zero: -0.0 equals 0.0, and is not less than it.
verified bool zeros_equal()
    ensures (result)
{
    return -0.0 == 0.0;
}

verified bool zeros_ordered()
    ensures (!result)
{
    return -0.0 < 0.0;
}

// A division whose divisor the kernel evaluates to be no zero.
verified double halved()
    ensures (result == 1.5)
{
    return 3.0 / 2.0;
}

// Each update a local can take, in order.
verified double updated()
    ensures (result == 2.25)
{
    double x = 0.5;
    x += 1.0;
    x *= 3.0;
    x /= 2.0;
    x -= 1.0;
    ++x;
    x--;
    x++;
    return x;
}

// Truncation toward zero, at the bounds a type holds: -0.5 is 0, which
// `unsigned` holds, and each value just inside `int`'s range is its bound.
verified int truncated()
    ensures (result == -2)
{
    return static_cast<int>(-2.75);
}

verified unsigned toward_zero()
    ensures (result == 0u)
{
    return static_cast<unsigned>(-0.5);
}

verified int greatest()
    ensures (result == 2147483647)
{
    return static_cast<int>(2147483647.5);
}

verified int least()
    ensures (result == -2147483647 - 1)
{
    return static_cast<int>(-2147483648.75);
}

// Narrowing rounds to the nearest binary32 value; widening is exact.
verified float narrowed()
    ensures (result == 0.1f)
{
    return static_cast<float>(0.1);
}

verified double widened()
    ensures (result == 0.5)
{
    return 0.5f;
}

// Comparisons are values, each restated as the operation it is.
verified bool less(double a, double b)
    ensures (result == (a < b))
{
    return a < b;
}

verified bool at_least(float a, float b)
    ensures (result == (b <= a))
{
    return a >= b;
}

verified bool differs(double a, double b)
    ensures (result == !(a == b))
{
    return a != b;
}

// Rows of the float lemma table: an integer's conversion keeps its order, `<`
// is transitive, and no value is less than itself.
verified bool ordered(int m, int n)
    expects (m <= n)
    ensures (result)
{
    return static_cast<double>(m) <= static_cast<double>(n);
}

verified bool chained(double a, double b, double c)
    expects (a < b && b < c)
    ensures (result)
{
    return a < c;
}

verified bool irreflexive(double x)
    ensures (!result)
{
    return x < x;
}

// A claim that mentions no floating value and rests on one through a call.
verified bool ordered_integers(int m, int n)
    expects (m <= n)
    ensures (result)
{
    return ordered(m, n);
}

// Subnormals: the least binary32 value is 2^-149, and half of it is a tie
// between it and +0, rounded to the even one, +0. An underflow owes nothing.
verified bool least_subnormal()
    ensures (result)
{
    return 1e-45f > 0.0f;
}

verified bool underflow()
    ensures (result)
{
    return 1e-45f / 2.0f == 0.0f;
}

// A call inside a floating operation owes its precondition there, and gives
// its postcondition to the value the operation computes.
verified int identity(int n)
    expects (n >= 0 && n < 10)
    ensures (result == n)
{
    return n;
}

verified bool converted_call(int n)
    expects (n >= 0 && n < 10)
    ensures (result == (static_cast<double>(n) < 100.0))
{
    return static_cast<double>(identity(n)) < 100.0;
}

// A comparison decides a path; a NaN takes the path on which neither holds.
verified int sign(double x)
    ensures (result == (x < 0.0 ? -1 : (x > 0.0 ? 1 : 0)))
{
    if (x < 0.0) {
        return -1;
    }
    if (x > 0.0) {
        return 1;
    }
    return 0;
}

verified int unordered_or_zero(double x)
    expects (!(x < 0.0) && !(x > 0.0))
    ensures (result == 0)
{
    return sign(x);
}

// Members and elements of floating type, read, written and passed whole.
struct Point {
    double x;
    float y;
};

verified Point moved(Point p)
    ensures (result.x == 1.5 && !(result.y < p.y))
{
    p.x = 3.0;
    p.x /= 2.0;
    return p;
}

verified double scaled()
    ensures (result == 0.25)
{
    double values[2] = {0.5, 1.0};
    values[1] = values[0] * 0.5;
    return values[1];
}

// A `float` steps by a `float` one. `int`'s least value is a `float` value
// one less than which `float` does not hold: it bounds the truncation itself.
verified float stepped()
    ensures (result == 2.5f)
{
    float x = 0.5f;
    ++x;
    x++;
    return x;
}

verified int least_float()
    ensures (result == -2147483647 - 1)
{
    return static_cast<int>(-2147483648.0f);
}

// Unknowns that literal bounds make defined. Each operand's bounds bound the
// operation's value through rows of the kernel's float lemma table: its
// monotonicity in each operand, chained, and finiteness between finite
// bounds. So none overflows, has no NaN, divides by zero or truncates out of
// range, and the bounds prove the claims. A product of operands of either
// sign is taken by cases on one's sign.
verified double bounded_sum(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0)
    ensures (result >= -2.0 && result <= 2.0)
{
    return x + y;
}

verified double bounded_difference(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0)
    ensures (result >= -2.0 && result <= 2.0)
{
    return x - y;
}

verified double bounded_product(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0)
    ensures (result >= -1.0 && result <= 1.0)
{
    return x * y;
}

verified double bounded_quotient(double x, double y)
    expects (x > -1.0 && x < 1.0 && y > 0.5 && y < 2.0)
    ensures (result >= -2.0 && result <= 2.0)
{
    return x / y;
}

// A factor that is itself an operation is taken by cases on its sign too.
verified double bounded_compound_product(double x, double y, double z)
    expects (x > -1.0 && x < 1.0 && y > -1.0 && y < 1.0 && z > -1.0 && z < 1.0)
    ensures (result >= -2.0 && result <= 2.0)
{
    return z * (x + y);
}

// A divisor bounded to one strict sign, here negative, bounds the quotient.
verified double bounded_negative_quotient(double x, double y)
    expects (x > -1.0 && x < 1.0 && y >= -2.0 && y <= -0.5)
    ensures (result >= -2.0 && result <= 2.0)
{
    return x / y;
}

verified double bounded_negation(double x)
    expects (x > -1.0 && x < 1.0)
    ensures (result >= -1.0 && result <= 1.0)
{
    return -x;
}

verified int bounded_truncation(float x)
    expects (x > -100.0f && x < 100.0f)
    ensures (true)
{
    return static_cast<int>(x);
}

// Above -1, a value truncates toward zero to an `unsigned` value.
verified unsigned bounded_unsigned(double x)
    expects (x > -1.0 && x < 100.0)
    ensures (true)
{
    return static_cast<unsigned>(x);
}

// Of upper bounds stated together, the row search orders `y` below 1 by the
// one below 1: a closed premise of a row is checked, and one that fails, as
// `2.0 < 1.0` does, sends the search to the next bound.
verified bool below_one(double y)
    expects (y < 2.0 && y < 0.5 && y < 3.0)
    ensures (result)
{
    return y < 1.0;
}

law audit_float_order(double x, double y)
    proves ((x < y) ==> (y > x));

law audit_float_constants()
    proves ((6.0 / 2.0 == 3.0) && (1.0 + 2.0 == 3.0));

int main() {
    std::printf("%d %d %.1f %d %d %.2f %.2f\n", tenths_double(), tenths_float(), past_precision(), zeros_equal(),
                zeros_ordered(), halved(), updated());
    std::printf("%d %u %d %d %.9f %.2f\n", truncated(), toward_zero(), greatest(), least(), narrowed(), widened());
    std::printf("%d %d %d %d %d %d %d\n", less(1.0, 2.0), at_least(2.0f, 2.0f), differs(1.0, 1.0), ordered(-3, 4),
                chained(1.0, 2.0, 3.0), irreflexive(0.5), ordered_integers(5, 5));
    std::printf("%d %d %d\n", least_subnormal(), underflow(), converted_call(7));
    const Point p = moved(Point{0.0, 2.5f});
    std::printf("%d %d %d %.2f %.2f %.2f %.2f %d\n", sign(-2.0), sign(0.0), unordered_or_zero(-0.0), p.x,
                static_cast<double>(p.y), scaled(), static_cast<double>(stepped()), least_float());
    std::printf("%.2f %.2f %.2f %.2f %.2f %.2f %.2f %d %u\n", bounded_sum(0.5, 0.25), bounded_difference(0.5, 0.25),
                bounded_product(-0.5, 0.5), bounded_compound_product(0.5, 0.5, -0.5), bounded_quotient(0.5, 1.0),
                bounded_negative_quotient(0.5, -1.0), bounded_negation(0.75), bounded_truncation(-99.5f),
                bounded_unsigned(-0.5));
    std::printf("%d\n", below_one(0.25));
    return 0;
}
