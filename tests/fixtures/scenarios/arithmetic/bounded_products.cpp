// A product fits its type where its factors are bounded well enough, whatever
// the types they had before they were converted to the one they are multiplied in.
//
// SPEC: ARITH-002, ARITH-008, DEFINEDBEHAVIOR-001

namespace bounded_products {

verified int true_two_bounded_factors(int a, int b)
    expects (a >= 0 && a <= 1000 && b >= 0 && b <= 1000)
    ensures (result == a * b)
{
    return a * b;
}

verified int true_factors_of_either_sign(int a, int b)
    expects (a >= -1000 && a <= 1000 && b >= -1000 && b <= 1000)
    ensures (result == a * b)
{
    return a * b;
}

verified long long true_wider_and_narrower_factor(long long total, int factor)
    expects (total >= 0 && total <= 1000000 && factor >= 0 && factor <= 100)
    ensures (result == total * factor)
{
    return total * factor;
}

verified long long true_narrower_and_wider_factor(int factor, long long total)
    expects (total >= 0 && total <= 1000000 && factor >= 0 && factor <= 100)
    ensures (result == factor * total)
{
    return factor * total;
}

verified long long true_conversion_written_out(long long total, int factor)
    expects (total >= 0 && total <= 1000000 && factor >= 0 && factor <= 100)
    ensures (result == total * static_cast<long long>(factor))
{
    return total * static_cast<long long>(factor);
}

verified long long true_both_converted(int a, int b)
    ensures (result == static_cast<long long>(a) * static_cast<long long>(b))
{
    return static_cast<long long>(a) * static_cast<long long>(b);
}

verified int true_bytes_never_overflow(unsigned char a, unsigned char b)
    ensures (result >= 0 && result <= 65025)
{
    return a * b;
}

verified int true_constant_factor(int a)
    expects (a >= -1000 && a <= 1000)
    ensures (result >= -7000 && result <= 7000)
{
    return 7 * a;
}

verified int true_three_factors(int a, int b, int c)
    expects (a >= 0 && a <= 100 && b >= 0 && b <= 100 && c >= 0 && c <= 100)
    ensures (result == a * b * c)
{
    return a * b * c;
}

verified int true_square_is_not_negative(int a)
    expects (a >= -46340 && a <= 46340)
    ensures (result >= 0)
{
    return a * a;
}

verified int true_product_of_a_difference(int a, int b)
    expects (a >= 0 && a <= 100 && b >= 0 && b <= 100)
    ensures (result == (a - b) * (a + b))
{
    return (a - b) * (a + b);
}

// 46341 squared is past the greatest `int`.
verified int false_square_of_one_too_many(int a)
    expects (a >= 0 && a <= 46341)
{
    return a * a;
}

verified long long false_product_before_the_conversion(int a, int b) {
    return static_cast<long long>(a * b);
}

verified int false_only_one_factor_is_bounded(int a, int b)
    expects (a >= 0 && a <= 2)
{
    return a * b;
}

verified int false_least_value_times_minus_one(int a)
    expects (a <= 0)
{
    return a * -1;
}

verified int false_bytes_stay_bytes(unsigned char a, unsigned char b)
    ensures (result <= 255)
{
    return a * b;
}

verified unsigned short false_shorts_multiply_as_unsigned(unsigned short a, unsigned short b) {
    return static_cast<unsigned short>(a * b);
}

} // namespace bounded_products
