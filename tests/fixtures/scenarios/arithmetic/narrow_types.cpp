// SPEC: ARITH-003, ARITH-008
// Operands narrower than `int` are promoted, so the operation is one on `int`
// and only the conversion back wraps.

verified int true_sum_of_bytes_is_an_int()
    ensures (result == 510)
{
    const unsigned char a = 255;
    const unsigned char b = 255;
    return a + b;
}

verified unsigned char true_byte_increment_wraps()
    ensures (result == 0)
{
    unsigned char c = 255;
    ++c;
    return c;
}

verified unsigned char true_byte_compound_addition_wraps()
    ensures (result == 4)
{
    unsigned char c = 250;
    c += 10;
    return c;
}

verified unsigned char false_byte_compound_addition_grows(unsigned char c)
    ensures (result >= c)
{
    unsigned char d = c;
    d += 1;
    return d;
}

verified int true_complement_of_a_byte_is_negative()
    ensures (result == -1)
{
    const unsigned char c = 0;
    return ~c;
}

verified bool false_complement_of_a_byte_is_a_byte()
    ensures (result == true)
{
    const unsigned char c = 0;
    return ~c == 255;
}

verified unsigned char true_complement_converted_back()
    ensures (result == 255)
{
    const unsigned char c = 0;
    return static_cast<unsigned char>(~c);
}

verified int false_product_of_shorts()
    ensures (true)
{
    const unsigned short a = 65535;
    return a * a;
}

verified unsigned true_product_of_shorts_as_unsigned()
    ensures (result == 4294836225u)
{
    const unsigned short a = 65535;
    return static_cast<unsigned>(a) * a;
}

verified int true_negative_byte()
    ensures (result == -128)
{
    const signed char c = -128;
    return c;
}

verified int true_negation_of_the_least_byte()
    ensures (result == 128)
{
    const signed char c = -128;
    return -c;
}

verified bool true_difference_of_bytes_may_be_negative()
    ensures (result == true)
{
    const unsigned char a = 1;
    const unsigned char b = 2;
    return a - b < 0;
}

verified bool false_difference_of_bytes_wraps()
    ensures (result == true)
{
    const unsigned char a = 1;
    const unsigned char b = 2;
    return a - b == 255;
}

verified int true_shift_of_a_byte_leaves_the_byte()
    ensures (result == 256)
{
    const unsigned char c = 1;
    return c << 8;
}

verified int true_bool_sum()
    ensures (result == 2)
{
    const bool a = true;
    const bool b = true;
    return a + b;
}

verified bool true_bool_of_any_nonzero()
    ensures (result == true)
{
    const int x = 2;
    const bool b = x;
    return b == true;
}

verified bool false_bool_after_a_narrowing()
    ensures (result == true)
{
    const unsigned x = 256u;
    return static_cast<bool>(static_cast<unsigned char>(x));
}

verified unsigned short true_wide_character_unit()
    ensures (result == 65535)
{
    const char16_t c = static_cast<char16_t>(65535);
    return c;
}
