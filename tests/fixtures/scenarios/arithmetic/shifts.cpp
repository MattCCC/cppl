// SPEC: ARITH-005, DEFINEDBEHAVIOR-004, DEFINEDBEHAVIOR-005
// STANDARDS: c++20 c++23
// A shift is owed to stay below the width of the promoted left operand.

verified unsigned false_shift_by_any_count(unsigned x, unsigned n)
    ensures (true)
{
    return x << n;
}

verified unsigned false_shift_by_the_width(unsigned x, unsigned n)
    expects (n <= 32u)
    ensures (true)
{
    return x >> n;
}

verified unsigned true_shift_below_the_width(unsigned x, unsigned n)
    expects (n < 32u)
    ensures (result <= x)
{
    return x >> n;
}

verified int false_shift_by_a_negative_count(int n)
    expects (n < 8)
    ensures (true)
{
    return 1 << n;
}

verified unsigned true_masked_count(unsigned x, unsigned n)
    ensures (true)
{
    return x << (n & 31u);
}

verified unsigned true_lowest_bit_falls_out()
    ensures (result == 2147483647u)
{
    const unsigned x = 4294967295u;
    return x >> 1;
}

verified unsigned true_highest_bit_falls_out()
    ensures (result == 0u)
{
    const unsigned x = 2147483648u;
    return x << 1;
}

verified int true_right_shift_keeps_the_sign()
    ensures (result == -1)
{
    const int x = -1;
    return x >> 31;
}

verified int true_right_shift_rounds_down()
    ensures (result == -4)
{
    const int x = -7;
    return x >> 1;
}

verified int false_right_shift_divides()
    ensures (result == -3)
{
    const int x = -7;
    return x >> 1;
}

// Signed left shift is modular since C++20.
verified int true_left_shift_into_the_sign()
    ensures (result == -2147483647 - 1)
{
    const int x = 1;
    return x << 31;
}

// The width of the left operand counts, never that of the count.
verified unsigned long long true_wide_shift(unsigned long long x)
    ensures (true)
{
    return x >> 63;
}

verified unsigned false_narrow_left_operand(unsigned x)
    ensures (true)
{
    const unsigned long long n = 40ull;
    return x >> n;
}

verified unsigned long long false_widened_after_the_shift()
    ensures (result == 1099511627776ull)
{
    const unsigned one = 1u;
    const unsigned n = 8u;
    return static_cast<unsigned long long>(one << (n + 32u));
}

verified unsigned long long true_widened_before_the_shift()
    ensures (result == 1099511627776ull)
{
    const unsigned one = 1u;
    return static_cast<unsigned long long>(one) << 40;
}

// A byte is promoted to `int` first, so 31 is allowed and 8 loses nothing.
verified int true_promoted_left_operand()
    ensures (result == 65280)
{
    const unsigned char c = 255;
    return c << 8;
}
