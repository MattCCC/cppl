// SPEC: CONSTRUCT-035, CONSTRUCT-036, CONSTRUCT-037
// Bitwise operations, and the identities programs rely on.
#include <bit>

verified unsigned true_and_is_no_greater(unsigned a, unsigned b)
    ensures (result <= a && result <= b)
{
    return a & b;
}

verified unsigned true_or_is_no_smaller(unsigned a, unsigned b)
    ensures (result >= a && result >= b)
{
    return a | b;
}

verified unsigned false_or_adds(unsigned a, unsigned b)
    ensures (result == a + b)
{
    return a | b;
}

verified unsigned true_or_adds_disjoint_bits(unsigned a)
    ensures (result == (a & 65280u) + (a & 255u))
{
    return (a & 65280u) | (a & 255u);
}

verified unsigned true_complement_is_minus_one_less(unsigned a)
    ensures (result == 0u - a)
{
    return ~a + 1u;
}

verified bool true_power_of_two()
    ensures (result == true)
{
    const unsigned x = 4096u;
    return (x & (x - 1u)) == 0u;
}

verified bool false_zero_is_no_power_of_two()
    ensures (result == false)
{
    const unsigned x = 0u;
    return (x & (x - 1u)) == 0u;
}

verified unsigned true_mask_is_a_remainder(unsigned x)
    ensures (result == x % 16u)
{
    return x & 15u;
}

verified unsigned false_mask_is_any_remainder(unsigned x)
    ensures (result == x % 10u)
{
    return x & 9u;
}

verified int true_population_of_all_ones()
    ensures (result == 32)
{
    const unsigned x = 4294967295u;
    return std::popcount(x);
}

verified int true_leading_zeros_of_zero()
    ensures (result == 32)
{
    const unsigned x = 0u;
    return std::countl_zero(x);
}

verified int true_trailing_zeros_of_zero()
    ensures (result == 32)
{
    const unsigned x = 0u;
    return std::countr_zero(x);
}
