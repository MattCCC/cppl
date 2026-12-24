// `x op= e` computes in the common type and converts back; a prefix step yields
// the object, a postfix step the value it had; and since C++17 the right
// operand of an assignment is evaluated before the left one ([expr.ass]/1).
//
// SPEC: ARITH-008, ARITH-013, EXPR-008, EXPR-019, DEFINEDBEHAVIOR-001
// STANDARDS: c++17 c++20 c++23

namespace compound_updates {

verified unsigned char true_byte_wraps(unsigned char c)
    expects (c == 200u)
    ensures (result == 44u)
{
    c += 100;
    return c;
}

verified unsigned char false_byte_grows(unsigned char c)
    expects (c == 200u)
    ensures (result >= 200u)
{
    c += 100;
    return c;
}

// The sum is an `int`, so nothing overflows, but the conversion back owes that
// the value fits, although C++20 reduces it (ARITH-008).
verified int true_signed_byte_steps_to_its_limit(signed char c)
    expects (c == 126)
    ensures (result == 127)
{
    ++c;
    return c;
}

verified int false_signed_byte_steps_past_its_limit(signed char c)
    expects (c == 127)
    ensures (result == -128)
{
    ++c;
    return c;
}

verified int false_int_steps_past_its_limit(int n)
    ensures (result > n)
{
    ++n;
    return n;
}

verified unsigned true_postfix_yields_the_old_value(unsigned n)
    expects (n == 5u)
    ensures (result == 5u)
{
    return n++;
}

verified unsigned true_prefix_yields_the_new_value(unsigned n)
    expects (n == 5u)
    ensures (result == 6u)
{
    return ++n;
}

verified unsigned false_postfix_yields_the_new_value(unsigned n)
    expects (n == 5u)
    ensures (result == 6u)
{
    return n++;
}

verified unsigned true_both_steps(unsigned n)
    expects (n == 5u)
    ensures (result == 12u)
{
    const unsigned before = n++;
    const unsigned after = ++n;
    return before + after;
}

// The right side reads `i` before the subscript moves it on.
verified unsigned true_right_operand_first(unsigned (&a)[4], unsigned i)
    expects (i == 1u)
    ensures (result == 1u)
{
    a[i++] = i;
    return a[1];
}

verified unsigned false_left_operand_first(unsigned (&a)[4], unsigned i)
    expects (i == 1u)
    ensures (result == 2u)
{
    a[i++] = i;
    return a[1];
}

verified unsigned true_reads_itself_after_the_step(unsigned n)
    expects (n == 3u)
    ensures (result == 7u)
{
    n += n++;
    return n;
}

verified unsigned true_step_is_overwritten(unsigned n)
    expects (n == 3u)
    ensures (result == 4u)
{
    n = n++ + 1u;
    return n;
}

verified int true_scales_by_a_negative(int n)
    expects (n > -1000 && n < 1000)
    ensures (result == -n)
{
    n *= -1;
    return n;
}

verified int false_negates_the_least_value(int n)
    ensures (result == result)
{
    n *= -1;
    return n;
}

verified unsigned true_remainder_then_shift(unsigned n)
    ensures (result <= 24u)
{
    n %= 4u;
    n <<= 3u;
    return n;
}

verified unsigned false_shift_then_remainder(unsigned n)
    expects (n == 1u)
    ensures (result == 8u)
{
    n <<= 3u;
    n %= 4u;
    return n;
}

// An unsigned update by a negative number wraps to what subtraction gives.
verified unsigned true_adds_a_negative(unsigned n)
    expects (n >= 1u)
    ensures (result == n - 1u)
{
    unsigned kept = n;
    kept += -1;
    return kept;
}

// A narrow divided in place: computed as `int`, toward zero.
verified int true_divides_toward_zero(short n)
    expects (n == -7)
    ensures (result == -3)
{
    n /= 2;
    return n;
}

verified int false_divides_downward(short n)
    expects (n == -7)
    ensures (result == -4)
{
    n /= 2;
    return n;
}

} // namespace compound_updates
