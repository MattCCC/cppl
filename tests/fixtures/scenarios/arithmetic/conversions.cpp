// SPEC: ARITH-008
// A conversion to an unsigned type wraps, one to a signed type is owed to fit.

verified unsigned true_minus_one_as_unsigned()
    ensures (result == 4294967295u)
{
    const int x = -1;
    return static_cast<unsigned>(x);
}

verified unsigned char true_low_byte(unsigned x)
    ensures (result == x % 256u)
{
    return static_cast<unsigned char>(x);
}

verified unsigned false_byte_and_back(unsigned x)
    ensures (result == x)
{
    return static_cast<unsigned char>(x);
}

verified unsigned true_byte_and_back_when_it_fits(unsigned x)
    expects (x < 256u)
    ensures (result == x)
{
    return static_cast<unsigned char>(x);
}

verified int false_to_signed_out_of_range(unsigned x)
    ensures (result >= 0)
{
    return static_cast<int>(x);
}

verified int true_to_signed_in_range(unsigned x)
    expects (x <= 2147483647u)
    ensures (result >= 0)
{
    return static_cast<int>(x);
}

verified unsigned long long true_sign_extension()
    ensures (result == 18446744073709551615ull)
{
    const int x = -1;
    return static_cast<unsigned long long>(x);
}

verified unsigned long long true_zero_extension()
    ensures (result == 4294967295ull)
{
    const int x = -1;
    return static_cast<unsigned long long>(static_cast<unsigned>(x));
}

verified unsigned long long false_order_of_extensions(int x)
    ensures (result == static_cast<unsigned long long>(x))
{
    return static_cast<unsigned long long>(static_cast<unsigned>(x));
}

verified int true_implicit_from_bool(bool b)
    ensures (result == 0 || result == 1)
{
    return b;
}

verified unsigned true_conditional_picks_the_common_type(bool pick)
    ensures (result == 1u || result == 4294967295u)
{
    const int a = -1;
    const unsigned b = 1u;
    return pick ? a : b;
}

verified long long true_conditional_widens()
    ensures (result == -1)
{
    const int a = -1;
    const long long b = 5;
    return true ? a : b;
}

verified int true_character_value()
    ensures (result == 65)
{
    const char c = 'A';
    return c;
}

verified char true_digit(unsigned n)
    expects (n < 10u)
    ensures ('0' <= result && result <= '9')
{
    return static_cast<char>('0' + n);
}

verified char false_any_digit(unsigned n)
    ensures ('0' <= result && result <= '9')
{
    return static_cast<char>('0' + n % 11u);
}
