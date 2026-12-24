// SPEC: ARITH-004
// Unsigned arithmetic wraps modulo two to the width, at every width.

verified unsigned true_greatest_plus_one()
    ensures (result == 0u)
{
    const unsigned x = 4294967295u;
    return x + 1u;
}

verified unsigned false_greatest_plus_one_stays()
    ensures (result == 4294967295u)
{
    const unsigned x = 4294967295u;
    return x + 1u;
}

verified unsigned true_zero_minus_one()
    ensures (result == 4294967295u)
{
    const unsigned x = 0u;
    return x - 1u;
}

verified unsigned true_product_wraps_to_zero()
    ensures (result == 0u)
{
    const unsigned x = 65536u;
    return x * 65536u;
}

verified unsigned true_product_of_greatest()
    ensures (result == 1u)
{
    const unsigned x = 4294967295u;
    return x * x;
}

verified unsigned false_sum_is_never_smaller(unsigned a, unsigned b)
    ensures (result >= a)
{
    return a + b;
}

verified unsigned true_sum_that_fits(unsigned a, unsigned b)
    expects (b <= 4294967295u - a)
    ensures (result >= a && result >= b)
{
    return a + b;
}

verified unsigned true_difference_and_back(unsigned a, unsigned b)
    ensures (result == a)
{
    return (a - b) + b;
}

verified unsigned false_difference_is_smaller(unsigned a, unsigned b)
    ensures (result <= a)
{
    return a - b;
}

verified unsigned true_negation(unsigned x)
    ensures (result == 0u - x)
{
    return -x;
}

verified unsigned true_double_negation(unsigned x)
    ensures (result == x)
{
    return -(-x);
}

verified unsigned false_negation_differs(unsigned x)
    ensures (result != x)
{
    return -x;
}

verified unsigned true_complement(unsigned x)
    ensures (result == 4294967295u - x)
{
    return ~x;
}

verified unsigned long long true_wide_greatest_plus_one()
    ensures (result == 0ull)
{
    const unsigned long long x = 18446744073709551615ull;
    return x + 1ull;
}

verified unsigned long long false_wide_product_fits()
    ensures (result == 18446744073709551616.0)
{
    const unsigned long long x = 4294967296ull;
    return x * x;
}

verified unsigned long long true_widened_before_the_sum(unsigned a, unsigned b)
    ensures (result >= a)
{
    return static_cast<unsigned long long>(a) + b;
}

verified unsigned long long false_widened_after_the_sum(unsigned a, unsigned b)
    ensures (result >= a)
{
    return static_cast<unsigned long long>(a + b);
}

verified unsigned true_increment_at_the_limit()
    ensures (result == 0u)
{
    unsigned x = 4294967295u;
    ++x;
    return x;
}

verified unsigned true_postfix_gives_the_old_value()
    ensures (result == 0u)
{
    unsigned x = 0u;
    return x--;
}
