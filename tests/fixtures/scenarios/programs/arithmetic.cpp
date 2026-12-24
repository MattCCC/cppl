// What is proven of the machine's arithmetic is what the program computes: every
// claim here fixes a result for given operands, and `main` computes it.
//
// SPEC: ARITH-003, ARITH-006, ARITH-007, ARITH-008, ARITH-013
#include <climits>
#include <cstdint>

namespace {

verified int true_quotient(int a, int b)
    expects (a == -7 && b == 2)
    ensures (result == -3)
{
    return a / b;
}
verified int true_remainder(int a, int b)
    expects (a == -7 && b == 2)
    ensures (result == -1)
{
    return a % b;
}
verified int true_remainder_of_a_negative_divisor(int a, int b)
    expects (a == 7 && b == -2)
    ensures (result == 1)
{
    return a % b;
}
verified unsigned true_sum_wraps(unsigned a, unsigned b)
    expects (a == 4294967295u && b == 2u)
    ensures (result == 1u)
{
    return a + b;
}
verified unsigned true_product_wraps(unsigned a)
    expects (a == 65536u)
    ensures (result == 0u)
{
    return a * a;
}
verified unsigned true_difference_wraps(unsigned a, unsigned b)
    expects (a == 0u && b == 1u)
    ensures (result == 4294967295u)
{
    return a - b;
}
verified std::uint64_t true_wide_product(std::uint64_t a)
    expects (a == 4294967296u)
    ensures (result == 0u)
{
    return a * a;
}
verified int true_narrow_sum(unsigned char a, unsigned char b)
    expects (a == 255u && b == 255u)
    ensures (result == 510)
{
    return a + b;
}
verified unsigned char true_narrow_result(unsigned char a, unsigned char b)
    expects (a == 255u && b == 255u)
    ensures (result == 254u)
{
    return static_cast<unsigned char>(a + b);
}
verified unsigned true_sign_extends(signed char a)
    expects (a == -2)
    ensures (result == 4294967294u)
{
    return static_cast<unsigned>(a);
}
verified unsigned true_keeps_the_low_bits(std::uint64_t a)
    expects (a == 4294967299u)
    ensures (result == 3u)
{
    return static_cast<unsigned>(a);
}
verified int true_shifts_right_with_its_sign(int a)
    expects (a == -8)
    ensures (result == -2)
{
    return a >> 2;
}
verified unsigned true_shifts_right_with_zeros(unsigned a)
    expects (a == 4294967288u)
    ensures (result == 1073741822u)
{
    return a >> 2u;
}
verified unsigned true_masks(unsigned a, unsigned b)
    expects (a == 12u && b == 10u)
    ensures (result == 8u)
{
    return a & b;
}
verified unsigned true_joins(unsigned a, unsigned b)
    expects (a == 12u && b == 10u)
    ensures (result == 14u)
{
    return a | b;
}
verified unsigned true_differs(unsigned a, unsigned b)
    expects (a == 12u && b == 10u)
    ensures (result == 6u)
{
    return a ^ b;
}
verified unsigned true_complement(unsigned a)
    expects (a == 12u)
    ensures (result == 4294967283u)
{
    return ~a;
}
verified int true_negates(int a)
    expects (a == -2147483647)
    ensures (result == 2147483647)
{
    return -a;
}
verified bool true_mixed_comparison(int a, unsigned b)
    expects (a == -1 && b == 0u)
    ensures (result)
{
    return a > b;
}
verified long long true_common_type(bool chosen, int a, unsigned b)
    expects (chosen && a == -1 && b == 0u)
    ensures (result == 4294967295)
{
    return chosen ? a : b;
}
verified int true_step_in_the_middle(int a)
    expects (a == 3)
    ensures (result == 8)
{
    const int before = a++;
    return before + ++a;
}

} // namespace

int main() {
    const bool ok =
        true_quotient(-7, 2) == -3 && true_remainder(-7, 2) == -1 && true_remainder_of_a_negative_divisor(7, -2) == 1 &&
        true_sum_wraps(UINT_MAX, 2u) == 1u && true_product_wraps(65536u) == 0u &&
        true_difference_wraps(0u, 1u) == UINT_MAX && true_wide_product(4294967296u) == 0u &&
        true_narrow_sum(255u, 255u) == 510 && true_narrow_result(255u, 255u) == 254u &&
        true_sign_extends(-2) == 4294967294u && true_keeps_the_low_bits(4294967299u) == 3u &&
        true_shifts_right_with_its_sign(-8) == -2 && true_shifts_right_with_zeros(4294967288u) == 1073741822u &&
        true_masks(12u, 10u) == 8u && true_joins(12u, 10u) == 14u && true_differs(12u, 10u) == 6u &&
        true_complement(12u) == 4294967283u && true_negates(-INT_MAX) == INT_MAX && true_mixed_comparison(-1, 0u) &&
        true_common_type(true, -1, 0u) == 4294967295 && true_step_in_the_middle(3) == 8;
    return ok ? 0 : 1;
}
