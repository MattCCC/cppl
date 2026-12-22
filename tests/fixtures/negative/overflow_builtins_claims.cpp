// One claim past each function of tests/fixtures/overflow_builtins.cpp
// (SPEC.md ARITH-015): the stored value read where the flag may be true, the
// flag read backwards, and each bound one step past what the builtin computes.
// tests/negative/overflow_builtins.sh pins each refusal at its line.

#include <cstdint>

verified bool checked_sum(long a, long b, long& sum)
    ensures (sum == a + b)
{
    return __builtin_add_overflow(a, b, &sum);
}

verified bool add_checked(std::int64_t left, std::int64_t right, std::int64_t& sum)
    ensures (result == false ==> sum == left + right)
{
    return !__builtin_add_overflow(left, right, &sum);
}

verified int difference_or(int a, int b, int fallback)
    ensures (result == a - b)
{
    int difference = 0;
    if (__builtin_sub_overflow(a, b, &difference)) {
        return fallback;
    }
    return difference;
}

verified long product_or_zero(long a, long b)
    ensures (result == a * b)
{
    long product = 0;
    if (b == 0 || __builtin_mul_overflow(a, b, &product)) {
        return 0;
    }
    return product;
}

verified int bounded_sum(int a, int b, int limit)
    ensures (result <= limit)
{
    int sum = 0;
    if (__builtin_add_overflow(a, b, &sum) || sum > limit) {
        return -1;
    }
    return sum;
}

verified unsigned wrapped_product(unsigned a, unsigned b)
    ensures (b != 0 ==> result >= a)
{
    unsigned product = 0;
    const bool overflowed = __builtin_mul_overflow(a, b, &product);
    if (overflowed) {
        return product;
    }
    return product;
}

verified unsigned wrapped_difference(unsigned a, unsigned b)
    ensures (result <= a)
{
    unsigned difference = 0;
    __builtin_sub_overflow(a, b, &difference);
    return difference;
}

verified bool overflow_of(unsigned a, unsigned b)
    ensures (result == (a > 4294967294u - b))
{
    unsigned sum = 0;
    return __builtin_add_overflow(a, b, &sum);
}

verified int promoted_sum(short a, short b)
    ensures (result < 65534)
{
    int sum = 0;
    if (__builtin_add_overflow(a, b, &sum)) {
        return 0;
    }
    return sum;
}

verified long accumulated(long total, long step)
    ensures (step > 0 ==> result > total)
{
    long running = total;
    if (__builtin_add_overflow(running, step, &running)) {
        return total;
    }
    return running;
}

// The stored value read without the flag, where the contract assumes the
// exact result.
verified long unchecked_sum(long a, long b)
    ensures (result == a + b)
{
    long sum = 0;
    __builtin_add_overflow(a, b, &sum);
    return sum;
}

verified long checked_total(long step, int count)
    expects (step >= 0 && count >= 0)
    ensures (result >= 0)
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

// Only the sum past the largest value, where it may also fall below the
// smallest.
verified bool overflow_cause(std::int64_t left, std::int64_t right, std::int64_t& sum)
    ensures (result == true ==> (right > 0 && left > INT64_MAX - right))
{
    return __builtin_add_overflow(left, right, &sum);
}

// SPEC: ARITH-015. The last product outside each proven bound still wraps.
verified bool signed_byte_past(signed char a, signed char b, signed char& v)
    expects (a == 8 && b == 16)
    ensures (result == false)
{
    return __builtin_mul_overflow(a, b, &v);
}

verified bool unsigned_byte_past(unsigned char a, unsigned char b, unsigned char& v)
    expects (a == 16 && b == 16)
    ensures (v == 255)
{
    return __builtin_mul_overflow(a, b, &v);
}

verified bool oversized(unsigned a, unsigned b, unsigned& v)
    expects (b > 1u && a <= 4294967295u / b + 1u)
    ensures (result == false)
{
    return __builtin_mul_overflow(a, b, &v);
}

int main() {
    return 0;
}
