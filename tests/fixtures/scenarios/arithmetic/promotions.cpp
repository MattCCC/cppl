// SPEC: ARITH-002, DEFINEDBEHAVIOR-001
// Operands narrower than `int` are promoted before the operation, operands of
// mixed signedness are converted, and a cast keeps the low bits.

verified bool true_minus_one_is_not_below_one_unsigned()
    ensures (!result)
{
    const int a = -1;
    const unsigned b = 1u;
    return static_cast<unsigned>(a) < b;
}

verified bool false_minus_one_is_below_one_unsigned()
    ensures (result)
{
    const int a = -1;
    const unsigned b = 1u;
    return static_cast<unsigned>(a) < b;
}

verified int true_narrow_operands_are_promoted()
    ensures (result == 300)
{
    const unsigned char a = 200;
    const unsigned char b = 100;
    return a + b;
}

verified int false_narrow_sum_wraps_before_it_is_widened()
    ensures (result == 44)
{
    const unsigned char a = 200;
    const unsigned char b = 100;
    return a + b;
}

verified int true_cast_sum_keeps_the_low_bits()
    ensures (result == 44)
{
    const unsigned char a = 200;
    const unsigned char b = 100;
    return static_cast<unsigned char>(a + b);
}

verified int true_short_product_fits(short a, short b)
    ensures (result <= 1073741824)
{
    return a * b;
}

verified int false_unsigned_short_product_fits(unsigned short a, unsigned short b)
    ensures (true)
{
    return a * b;
}

verified unsigned true_unsigned_short_product_as_unsigned(unsigned short a, unsigned short b)
    ensures (true)
{
    return static_cast<unsigned>(a) * b;
}

verified int true_division_truncates_toward_zero()
    ensures (result == -3)
{
    const int a = -7;
    const int b = 2;
    return a / b;
}

verified int false_division_rounds_down()
    ensures (result == -4)
{
    const int a = -7;
    const int b = 2;
    return a / b;
}

verified int true_remainder_has_the_sign_of_the_dividend()
    ensures (result == -1)
{
    const int a = -7;
    const int b = 2;
    return a % b;
}

verified int true_remainder_ignores_the_sign_of_the_divisor()
    ensures (result == 1)
{
    const int a = 7;
    const int b = -2;
    return a % b;
}

verified int false_remainder_is_never_negative(int a, int b)
    expects (b > 0)
    ensures (result >= 0)
{
    return a % b;
}

verified int true_remainder_of_a_nonnegative(int a, int b)
    expects (a >= 0 && b > 0)
    ensures (result >= 0 && result < b)
{
    return a % b;
}

verified unsigned true_negated_unsigned_wraps()
    ensures (result == 4294967295u)
{
    const unsigned x = 1u;
    return 0u - x;
}

verified int true_complement_of_a_promoted_byte()
    ensures (result == -256)
{
    const unsigned char c = 255;
    return ~c;
}

verified bool false_complement_of_a_full_byte_is_zero()
    ensures (result)
{
    const unsigned char c = 255;
    return ~c == 0;
}

verified int true_truths_add_up()
    ensures (result == 2)
{
    const bool a = true;
    const bool b = true;
    return a + b;
}

verified bool true_any_nonzero_value_is_true()
    ensures (result)
{
    const int x = 256;
    return static_cast<bool>(x);
}

verified bool false_truth_survives_truncation()
    ensures (result)
{
    const int x = 256;
    return static_cast<bool>(static_cast<unsigned char>(x));
}

// A cast to a signed type is owed to keep the value.
verified int false_cast_to_a_signed_byte_of_what_it_cannot_hold()
    ensures (true)
{
    const int x = 128;
    return static_cast<signed char>(x);
}

verified unsigned true_mixed_arms_are_unsigned(bool first)
    ensures (first || result == 4294967295u)
{
    const int a = -1;
    const unsigned b = 0u;
    return first ? b : static_cast<unsigned>(a);
}

verified long long false_product_is_widened_too_late(int a, int b)
    ensures (true)
{
    return a * b;
}

verified long long true_product_of_widened_operands(int a, int b)
    ensures (true)
{
    return static_cast<long long>(a) * b;
}

verified bool false_wrapped_difference_is_below_its_minuend(unsigned a, unsigned b)
    expects (a < b)
    ensures (result)
{
    return a - b < a;
}

verified bool true_wrapped_difference_is_above_its_minuend(unsigned a, unsigned b)
    expects (a < b)
    ensures (result)
{
    return a - b > a;
}

enum Shade : unsigned char { Dark = 1, Bright = 255 };

verified int true_enumerator_is_promoted()
    ensures (result == 256)
{
    const Shade shade = Bright;
    return shade + 1;
}

verified int true_digits_are_adjacent()
    ensures (result == 9)
{
    return '9' - '0';
}

verified unsigned long long true_wide_shift()
    ensures (result == 4294967296ull)
{
    const unsigned n = 32u;
    return 1ull << n;
}

verified unsigned false_narrow_shift_by_the_width()
    ensures (true)
{
    const unsigned n = 32u;
    return 1u << n;
}

verified unsigned true_greatest_wraps_to_zero()
    ensures (result == 0u)
{
    unsigned x = 4294967295u;
    ++x;
    return x;
}

verified unsigned true_zero_wraps_to_greatest()
    ensures (result == 4294967295u)
{
    unsigned x = 0u;
    x--;
    return x;
}

verified unsigned true_compound_shift_and_mask(unsigned x)
    ensures (result < 16u)
{
    unsigned y = x;
    y >>= 4;
    y &= 15u;
    return y;
}

verified unsigned false_halving_then_doubling_restores(unsigned x)
    ensures (result == x)
{
    return (x / 2u) * 2u;
}

verified unsigned true_halving_then_doubling_an_even(unsigned x)
    expects (x % 2u == 0u)
    ensures (result == x)
{
    return (x / 2u) * 2u;
}

verified long long false_least_wide_negated()
    ensures (true)
{
    const long long x = -9223372036854775807ll - 1;
    return -x;
}

verified unsigned long long true_wide_unsigned_sum_wraps()
    ensures (result == 0ull)
{
    const unsigned long long x = 18446744073709551615ull;
    return x + 1ull;
}
