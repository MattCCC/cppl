// Checked arithmetic builtins (SPEC.md 29.8, ARITH-015, ARITH-016, ARITH-017).
//
// `__builtin_add_overflow(a, b, &r)`, `__builtin_sub_overflow` and
// `__builtin_mul_overflow` compute the exact result, store it reduced into the
// type of `r`, and return whether it was not a value of that type. The core
// states the stored value as its wrapping primitive and the returned flag as
// the negated representability test, so a contract that reads the stored value
// only where the flag is false is proven from the operands, and one that reads
// it where the flag may be true is refused by its twin in
// tests/fixtures/negative/overflow_builtins_claims.cpp. `main` runs every
// function and checks what it computes.

#include <cstdint>

// SPEC: ARITH-015, ARITH-016
verified bool checked_sum(long a, long b, long& sum)
    ensures (result == false -> sum == a + b)
{
    return __builtin_add_overflow(a, b, &sum);
}

verified bool add_checked(std::int64_t left, std::int64_t right, std::int64_t& sum)
    ensures (result == true -> sum == left + right)
{
    return !__builtin_add_overflow(left, right, &sum);
}

verified int difference_or(int a, int b, int fallback)
    ensures (result == fallback || result == a - b)
{
    int difference = 0;
    if (__builtin_sub_overflow(a, b, &difference)) {
        return fallback;
    }
    return difference;
}

// SPEC: ARITH-017
verified long product_or_zero(long a, long b)
    ensures ((b == 0 -> result == 0) && (result == 0 || result == a * b))
{
    long product = 0;
    if (b == 0 || __builtin_mul_overflow(a, b, &product)) {
        return 0;
    }
    return product;
}

verified int bounded_sum(int a, int b, int limit)
    ensures (result <= limit || result == -1)
{
    int sum = 0;
    if (__builtin_add_overflow(a, b, &sum) || sum > limit) {
        return -1;
    }
    return sum;
}

verified unsigned wrapped_product(unsigned a, unsigned b)
    ensures (result == a * b)
{
    unsigned product = 0;
    const bool overflowed = __builtin_mul_overflow(a, b, &product);
    if (overflowed) {
        return product;
    }
    return product;
}

verified unsigned wrapped_difference(unsigned a, unsigned b)
    ensures (result == a - b)
{
    unsigned difference = 0;
    __builtin_sub_overflow(a, b, &difference);
    return difference;
}

verified bool overflow_of(unsigned a, unsigned b)
    ensures (result == (a > 4294967295u - b))
{
    unsigned sum = 0;
    return __builtin_add_overflow(a, b, &sum);
}

// The operands are converted to the type written before the operation: two
// `short` operands always fit an `int`.
verified int promoted_sum(short a, short b)
    ensures (result == a + b)
{
    int sum = 0;
    if (__builtin_add_overflow(a, b, &sum)) {
        return 0;
    }
    return sum;
}

// The object written may be an operand: it is read before it is written.
verified long accumulated(long total, long step)
    ensures (step > 0 -> result >= total)
{
    long running = total;
    if (__builtin_add_overflow(running, step, &running)) {
        return total;
    }
    return running;
}

// A loop carries the object the builtin writes, as it carries an assignment.
verified long checked_total(long step, int count)
    expects (step >= 0 && count >= 0)
    ensures (result >= -1)
{
    long total = 0;
    for (int i = 0; i < count; ++i)
        invariant (0 <= i && i <= count && total >= 0)
        decreases (static_cast<unsigned>(count - i))
    {
        if (__builtin_add_overflow(total, step, &total)) {
            return -1;
        }
    }
    return total;
}

// The builtin's `&sum` keeps no pointer to `sum`, so a write through another
// pointer cannot reach it.
verified long flagged_sum(long a, long b, bool* flag)
    expects (writable(flag))
    ensures (result == 0 || result == a + b)
{
    long sum = 0;
    const bool overflowed = __builtin_add_overflow(a, b, &sum);
    *flag = overflowed;
    if (overflowed) {
        return 0;
    }
    return sum;
}

// Which way the sum left the type turns on the sign of `right`, so the
// postcondition is proven by taking `right > 0` as cases.
verified bool overflow_cause(std::int64_t left, std::int64_t right, std::int64_t& sum)
    ensures (result == true -> ((right > 0 && left > INT64_MAX - right) || (right < 0 && left < INT64_MIN - right)))
{
    return __builtin_add_overflow(left, right, &sum);
}

// SPEC: ARITH-015, ARITH-016. The operation has the width of the
// destination, even when a C++ arithmetic expression would promote both
// arguments to int. A product can also be proved safe from a size limit.
verified bool sum_signed(signed char a, signed char b, signed char& v)
    ensures (result == (a + b > 127 || a + b < -128) && v == (a + b > 127    ? a + b - 256
                                                             : a + b < -128 ? a + b + 256
                                                                            : a + b))
{
    return __builtin_add_overflow(a, b, &v);
}

verified bool diff_unsigned(unsigned char a, unsigned char b, unsigned char& v)
    ensures (result == (a < b) && v == static_cast<unsigned char>(a - b))
{
    return __builtin_sub_overflow(a, b, &v);
}

verified bool prod_unsigned(unsigned char a, unsigned char b, unsigned char& v)
    ensures ((a <= 15 && b <= 15 -> result == false) && (a == 0 -> result == false && v == 0))
{
    return __builtin_mul_overflow(a, b, &v);
}

verified bool diff_signed(signed char a, signed char b, signed char& v)
    ensures (result == (a - b > 127 || a - b < -128) && v == (a - b > 127    ? a - b - 256
                                                             : a - b < -128 ? a - b + 256
                                                                            : a - b))
{
    return __builtin_sub_overflow(a, b, &v);
}

verified bool sum_unsigned(unsigned char a, unsigned char b, unsigned char& v)
    ensures (result == (a + b > 255) && v == static_cast<unsigned char>(a + b))
{
    return __builtin_add_overflow(a, b, &v);
}

verified bool prod_signed(signed char a, signed char b, signed char& v)
    ensures ((-8 <= a && a <= 7 && -8 <= b && b <= 7 -> result == false) &&
             (b == 0 -> result == false && v == 0))
{
    return __builtin_mul_overflow(a, b, &v);
}

verified bool twice(signed char a, signed char& v)
    ensures (result == (a < -64 || a > 63) && v == (a < -64  ? 2 * a + 256
                                                                                                  : a > 63 ? 2 * a - 256
                                                                                                           : 2 * a))
{
    return __builtin_mul_overflow(a, static_cast<signed char>(2), &v);
}

verified int mixed_product(unsigned char a, short b)
    ensures (result == a * b)
{
    int v;
    __builtin_mul_overflow(a, b, &v);
    return v;
}

verified bool checked_size(unsigned a, unsigned b, unsigned& v)
    expects (b > 0u && a <= 4294967295u / b)
    ensures (result == false && v == a * b)
{
    return __builtin_mul_overflow(a, b, &v);
}

verified bool checked_count(int a, int b, int& v)
    expects (a >= 0 && b > 0 && a <= 2147483647 / b)
    ensures (result == false && v == a * b)
{
    return __builtin_mul_overflow(a, b, &v);
}

// Check all 65,536 pairs at each signedness against exact int arithmetic.
// Compare residues in the unsigned type to avoid an out-of-range signed cast.
template <class T>
bool check_bytes(int low, bool (*sum)(T, T, T&), bool (*difference)(T, T, T&), bool (*product)(T, T, T&)) {
    for (int a = low; a < low + 256; ++a) {
        for (int b = low; b < low + 256; ++b) {
            const auto matches = [&](bool (*operation)(T, T, T&), int exact) {
                T stored = 0;
                const bool overflow = operation(static_cast<T>(a), static_cast<T>(b), stored);
                return overflow == (exact < low || exact >= low + 256) &&
                       static_cast<unsigned char>(stored) == static_cast<unsigned char>(exact);
            };
            if (!matches(sum, a + b) || !matches(difference, a - b) || !matches(product, a * b)) {
                return false;
            }
        }
    }
    return true;
}

int main() {
    long sum = 0;
    if (checked_sum(2, 3, sum) || sum != 5 || !checked_sum(9223372036854775807L, 1, sum)) {
        return 1;
    }
    std::int64_t checked = 0;
    if (!add_checked(40, 2, checked) || checked != 42 || add_checked(-9223372036854775807L - 1, -1, checked)) {
        return 2;
    }
    if (difference_or(7, 3, 0) != 4 || difference_or(-2147483647 - 1, 1, 9) != 9) {
        return 3;
    }
    if (product_or_zero(6, 7) != 42 || product_or_zero(5, 0) != 0 || product_or_zero(9223372036854775807L, 2) != 0) {
        return 4;
    }
    if (bounded_sum(2, 3, 10) != 5 || bounded_sum(8, 3, 10) != -1 || bounded_sum(2147483647, 1, 10) != -1) {
        return 5;
    }
    if (wrapped_product(65536u, 65537u) != 65536u || wrapped_difference(1u, 2u) != 4294967295u) {
        return 6;
    }
    if (!overflow_of(4294967295u, 1u) || overflow_of(1u, 2u)) {
        return 7;
    }
    if (promoted_sum(32767, 32767) != 65534 || accumulated(40, 2) != 42 ||
        accumulated(9223372036854775807L, 1) != 9223372036854775807L) {
        return 8;
    }
    if (checked_total(5, 4) != 20 || checked_total(4611686018427387904L, 2) != -1) {
        return 9;
    }
    bool flag = false;
    if (flagged_sum(2, 3, &flag) != 5 || flag || flagged_sum(9223372036854775807L, 1, &flag) != 0 || !flag) {
        return 10;
    }
    if (overflow_cause(1, 2, checked) || !overflow_cause(-9223372036854775807L - 1, -1, checked)) {
        return 11;
    }
    if (!check_bytes(-128, sum_signed, diff_signed, prod_signed) ||
        !check_bytes(0, sum_unsigned, diff_unsigned, prod_unsigned)) {
        return 12;
    }
    signed char twice_value = 0;
    if (twice(-64, twice_value) || twice_value != -128 || !twice(64, twice_value) || twice_value != -128 ||
        mixed_product(255, -32768) != -8355840) {
        return 13;
    }
    unsigned size = 0;
    int count = 0;
    if (checked_size(65535u, 65537u, size) || size != 4294967295u || checked_count(715827882, 3, count) ||
        count != 2147483646) {
        return 14;
    }
    return 0;
}
