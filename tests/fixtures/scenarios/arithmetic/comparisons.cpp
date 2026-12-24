// SPEC: ARITH-003, EXPR-012, EXPR-013
// A comparison is made at the common type, which turns a negative operand into
// a large one when the other operand is unsigned.
#include <utility>

verified bool true_minus_one_is_above_an_unsigned()
    ensures (result == false)
{
    const int a = -1;
    const unsigned b = 1u;
    return a < b;
}

verified bool false_minus_one_is_below_an_unsigned()
    ensures (result == true)
{
    const int a = -1;
    const unsigned b = 1u;
    return a < b;
}

verified bool true_minus_one_equals_the_greatest()
    ensures (result == true)
{
    const int a = -1;
    const unsigned b = 4294967295u;
    return a == b;
}

verified bool true_wider_type_keeps_the_sign()
    ensures (result == true)
{
    const long long a = -1;
    const unsigned b = 1u;
    return a < b;
}

verified bool true_library_comparison()
    ensures (result == true)
{
    const int a = -1;
    const unsigned b = 1u;
    return std::cmp_less(a, b);
}

verified bool true_bytes_compare_as_int()
    ensures (result == true)
{
    const signed char a = -1;
    const unsigned char b = 1;
    return a < b;
}

verified bool false_unsigned_is_below_zero(unsigned x)
    ensures (result == true)
{
    return x < 0u;
}

verified bool true_unsigned_is_never_below_zero(unsigned x)
    ensures (result == false)
{
    return x < 0u;
}

verified bool true_total(int a, int b)
    ensures (result == true)
{
    return a < b || a == b || a > b;
}

verified bool false_strict_order_is_total(int a, int b)
    ensures (result == true)
{
    return a < b || a > b;
}

verified bool true_transitive(int a, int b, int c)
    expects (a < b && b < c)
    ensures (result == true)
{
    return a < c;
}

verified bool true_countdown_test_never_fails(unsigned x)
    ensures (result == true)
{
    return x >= 0u;
}

verified int true_three_way_as_a_number(int a, int b)
    ensures (result == 0 || a != b)
{
    return (a > b) - (a < b);
}
