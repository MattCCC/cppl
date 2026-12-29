// SPEC: FLOAT-001, FLOAT-003
// FLAGS: -ffp-contract=off
// Sums, products, quotients and conversions of known floating values: each
// is the rounded result of its format, never the real number.

verified double true_exact_sum()
    ensures (result == 0.75)
{
    const double a = 0.5;
    const double b = 0.25;
    return a + b;
}

verified bool true_rounded_sum_differs_from_the_literal()
    ensures (result == false)
{
    const double a = 0.1;
    const double b = 0.2;
    return a + b == 0.3;
}

verified bool false_rounded_sum_is_the_literal()
    ensures (result == true)
{
    const double a = 0.1;
    const double b = 0.2;
    return a + b == 0.3;
}

verified double true_exact_product()
    ensures (result == 6.25)
{
    const double a = 2.5;
    return a * a;
}

verified double true_exact_quotient()
    ensures (result == 0.125)
{
    const double a = 1.0;
    const double b = 8.0;
    return a / b;
}

verified bool true_zeros_are_not_ordered()
    ensures (result == true)
{
    const double a = -0.0;
    const double b = 0.0;
    return !(a < b) && a == b;
}

verified int true_truncation_of_a_negative()
    ensures (result == -2)
{
    const double a = -2.75;
    return static_cast<int>(a);
}

verified double true_int_fits_a_double()
    ensures (result == 16777217.0)
{
    const int a = 16777217;
    return static_cast<double>(a);
}

verified bool true_int_to_float_rounds()
    ensures (result == true)
{
    const int a = 16777217;
    return static_cast<float>(a) == 16777216.0f;
}

verified bool true_float_literal_rounds_the_same_way()
    ensures (result == true)
{
    const int a = 16777217;
    return static_cast<float>(a) == 16777217.0f;
}

verified bool true_branch_on_a_comparison(double x)
    expects (x > 1.0)
    ensures (result == true)
{
    if (x > 0.5) {
        return true;
    }
    return false;
}

verified bool false_branch_on_a_value_that_may_be_nan(double x)
    ensures (result == true)
{
    if (x > 0.5) {
        return true;
    }
    return x <= 0.5;
}

verified double true_negation()
    ensures (result == -1.5)
{
    const double a = 1.5;
    return -a;
}

verified bool true_float_narrows_a_double()
    ensures (result == true)
{
    const double a = 0.1;
    const float b = static_cast<float>(a);
    return static_cast<double>(b) != a;
}

verified double true_maximum_of_two_known_values(double x, double y)
    expects (x == 1.5 && y == 2.5)
    ensures (result == 2.5)
{
    return x < y ? y : x;
}

verified bool false_subtraction_cancels_for_any_value(double x)
    ensures (result == true)
{
    return x - x == 0.0;
}

verified bool true_subtraction_cancels_for_a_finite_value()
    ensures (result == true)
{
    const double x = 1e300;
    return x - x == 0.0;
}
