// SPEC: FLOAT-001, FLOAT-003
// FLAGS: -ffp-contract=off
// NaN, the two zeros, infinities and rounding, where the rules of real numbers
// stop. A division by zero and an operation that leaves the range of its type
// have no defined behavior in C++, whatever IEC 60559 gives them.
#include <limits>

verified bool false_equal_to_itself(double x)
    ensures (result == true)
{
    return x == x;
}

verified bool true_equal_to_itself_unless_nan()
    ensures (result == true)
{
    const double x = 1.5;
    return x == x;
}

verified bool true_nan_differs_from_itself()
    ensures (result == true)
{
    const double x = std::numeric_limits<double>::quiet_NaN();
    return x != x;
}

verified bool true_nan_is_not_below()
    ensures (result == false)
{
    const double x = std::numeric_limits<double>::quiet_NaN();
    return x < 1.0 || x > 1.0 || x == 1.0;
}

verified bool false_order_is_total(double x, double y)
    ensures (result == true)
{
    return x < y || y < x || x == y;
}

verified bool true_zeros_are_equal()
    ensures (result == true)
{
    const double x = 0.0;
    const double y = -0.0;
    return x == y;
}

verified bool false_divides_by_zeros()
    ensures (result == false)
{
    const double x = 0.0;
    const double y = -0.0;
    return 1.0 / x == 1.0 / y;
}

verified double true_tenths()
    ensures (result != 0.3)
{
    const double x = 0.1;
    return x + 0.2;
}

verified double false_tenths()
    ensures (result == 0.3)
{
    const double x = 0.1;
    return x + 0.2;
}

verified bool true_absorbed()
    ensures (result == true)
{
    const double x = 9007199254740992.0;
    return x + 1.0 == x;
}

verified bool false_sum_in_any_order()
    ensures (result == true)
{
    const double big = 1.0e16;
    const double one = 1.0;
    return (big + one) + one == big + (one + one);
}

verified bool false_infinity_minus_infinity()
    ensures (result == false)
{
    const double x = std::numeric_limits<double>::infinity();
    const double y = x - x;
    return y == y;
}

verified bool false_overflow_is_infinite()
    ensures (result == true)
{
    const double x = std::numeric_limits<double>::max();
    return x * 2.0 == std::numeric_limits<double>::infinity();
}

verified bool true_infinity_is_above()
    ensures (result == true)
{
    const double x = std::numeric_limits<double>::infinity();
    return x > std::numeric_limits<double>::max() && -x < std::numeric_limits<double>::lowest();
}

verified double true_largest_halved(double x)
    expects (x == 1.0e308)
    ensures (result == 5.0e307)
{
    return x / 2.0;
}

verified float true_float_and_double_tenth()
    ensures (result == 0.1f)
{
    return 0.1f;
}

verified bool false_float_tenth_is_the_double_one()
    ensures (result == true)
{
    const float x = 0.1f;
    return x == 0.1;
}

verified double false_adding_zero_changes_nothing(double x)
    ensures (result == x)
{
    return x + 0.0;
}

verified double true_adding_zero_to_an_ordinary_number()
    ensures (result == 2.5)
{
    const double x = 2.5;
    return x + 0.0;
}

verified int false_any_double_fits_an_int(double x)
    ensures (true)
{
    return static_cast<int>(x);
}

verified int true_truncation_goes_to_zero()
    ensures (result == -2)
{
    const double x = -2.9;
    return static_cast<int>(x);
}
