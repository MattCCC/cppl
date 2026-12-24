// Operands of different types meet in a common type before the operation: small
// types in `int`, a signed one beside an unsigned one of the same width in the
// unsigned one ([conv.prom], [expr.arith.conv]).
//
// SPEC: ARITH-003, ARITH-006, ARITH-008, CONSTRUCT-014, CONSTRUCT-015

namespace mixed_operands {

enum Level { low = 1, high = 200 };

verified bool true_minus_one_is_not_below_one()
    ensures (result == false)
{
    const int minus_one = -1;
    const unsigned one = 1u;
    return minus_one < one;
}

verified bool false_compares_as_numbers()
    ensures (result)
{
    const int minus_one = -1;
    const unsigned one = 1u;
    return minus_one < one;
}

// A wider signed type holds every value of the unsigned one.
verified bool true_wider_type_compares_as_numbers()
    ensures (result)
{
    const long long minus_one = -1;
    const unsigned one = 1u;
    return minus_one < one;
}

verified int true_bytes_add_as_int(unsigned char a, unsigned char b)
    expects (a == 200u && b == 100u)
    ensures (result == 300)
{
    return a + b;
}

verified int false_bytes_add_as_bytes(unsigned char a, unsigned char b)
    expects (a == 200u && b == 100u)
    ensures (result == 44)
{
    return a + b;
}

verified int true_bytes_subtract_below_zero(unsigned char a, unsigned char b)
    expects (a == 0u && b == 1u)
    ensures (result == -1)
{
    return a - b;
}

verified int true_complement_of_a_byte(unsigned char a)
    expects (a == 0u)
    ensures (result == -1)
{
    return ~a;
}

verified int false_complement_stays_a_byte(unsigned char a)
    expects (a == 0u)
    ensures (result == 255)
{
    return ~a;
}

verified unsigned true_sign_is_extended(short s)
    expects (s == -1)
    ensures (result == 4294967295u)
{
    return static_cast<unsigned>(s);
}

verified unsigned false_sign_is_dropped(short s)
    expects (s == -1)
    ensures (result == 65535u)
{
    return static_cast<unsigned>(s);
}

verified int true_truth_values_add(bool a, bool b)
    expects (a && b)
    ensures (result == 2)
{
    return a + b;
}

verified int true_enumerators_add_as_int(Level a, Level b)
    expects (a == high && b == high)
    ensures (result == 400)
{
    return a + b;
}

// A shift has the type of its promoted left operand, not of a common type.
verified int true_byte_shifts_as_int(unsigned char a)
    expects (a == 1u)
    ensures (result == 256)
{
    return a << 8;
}

verified unsigned true_shift_ignores_the_type_of_its_count(unsigned long long count)
    expects (count == 31u)
    ensures (result == 2147483648u)
{
    return 1u << count;
}

// Both arms are converted to the common type, the one not chosen too.
verified long long true_arms_meet_in_unsigned(bool chosen)
    expects (chosen)
    ensures (result == 4294967295)
{
    return chosen ? -1 : 0u;
}

verified long long false_arm_keeps_its_own_type(bool chosen)
    expects (chosen)
    ensures (result == -1)
{
    return chosen ? -1 : 0u;
}

verified unsigned true_negation_of_an_unsigned(unsigned n)
    expects (n == 1u)
    ensures (result == 4294967295u)
{
    return -n;
}

verified long long false_negation_is_negative(unsigned n)
    expects (n == 1u)
    ensures (result == -1)
{
    return -n;
}

// Mixed 64-bit and 32-bit: the narrow operand is widened with its sign first.
verified unsigned long long true_minus_one_as_64_bits(unsigned long long n)
    expects (n == 1u)
    ensures (result == 0u)
{
    return n + -1;
}

verified unsigned long long false_minus_one_as_32_bits(unsigned long long n)
    expects (n == 1u)
    ensures (result == 4294967296u)
{
    return n + -1;
}

verified bool true_equal_after_conversion()
    ensures (result)
{
    return -1 == 4294967295u;
}

verified int true_character_arithmetic(char c)
    expects (c == 'a')
    ensures (result == 'b')
{
    return c + 1;
}

} // namespace mixed_operands
