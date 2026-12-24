// SPEC: ARITH-004, ARITH-007, DEFINEDBEHAVIOR-002, DEFINEDBEHAVIOR-003
// Division rounds toward zero, the remainder has the sign of the dividend, and
// the divisor is owed not to be zero.

verified int true_negative_dividend()
    ensures (result == -3)
{
    const int x = -7;
    return x / 2;
}

verified int false_negative_dividend_rounds_down()
    ensures (result == -4)
{
    const int x = -7;
    return x / 2;
}

verified int true_remainder_of_a_negative_dividend()
    ensures (result == -1)
{
    const int x = -7;
    return x % 2;
}

verified int true_remainder_by_a_negative_divisor()
    ensures (result == 1)
{
    const int x = 7;
    return x % -2;
}

verified int false_remainder_is_never_negative(int x)
    ensures (result >= 0)
{
    return x % 5;
}

verified int true_remainder_range(int x)
    ensures (-5 < result && result < 5)
{
    return x % 5;
}

verified int true_quotient_and_remainder(int x)
    ensures (result == x)
{
    return (x / 7) * 7 + x % 7;
}

verified unsigned false_any_divisor(unsigned x, unsigned y)
    ensures (true)
{
    return x / y;
}

verified unsigned false_any_modulus(unsigned x, unsigned y)
    ensures (true)
{
    return x % y;
}

verified unsigned true_divisor_not_zero(unsigned x, unsigned y)
    expects (y != 0u)
    ensures (result <= x)
{
    return x / y;
}

verified unsigned true_remainder_below_the_divisor(unsigned x, unsigned y)
    expects (y != 0u)
    ensures (result < y)
{
    return x % y;
}

verified unsigned false_divisor_tested_too_late(unsigned x, unsigned y)
    ensures (true)
{
    const unsigned q = x / y;
    if (y == 0u) {
        return 0u;
    }
    return q;
}

verified unsigned true_divisor_tested_first(unsigned x, unsigned y)
    ensures (result <= x)
{
    if (y == 0u) {
        return 0u;
    }
    return x / y;
}

verified bool true_short_circuit_protects(unsigned x, unsigned y)
    ensures (true)
{
    return y != 0u && x / y > 1u;
}

verified bool false_operands_the_wrong_way_round(unsigned x, unsigned y)
    ensures (true)
{
    return x / y > 1u && y != 0u;
}

// The signed operand is converted: the quotient is one of unsigned values.
verified unsigned true_mixed_signs()
    ensures (result == 2147483644u)
{
    const int x = -7;
    return x / 2u;
}

verified unsigned false_mixed_signs_keep_the_sign()
    ensures (result == 4294967293u)
{
    const int x = -7;
    return x / 2u;
}

verified unsigned false_divisor_that_wraps_to_zero(unsigned x, unsigned y)
    expects (y != 0u)
    ensures (true)
{
    return x / (y + 1u);
}
