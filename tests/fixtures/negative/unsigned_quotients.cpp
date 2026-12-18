// SPEC: ARITH-006, ARITH-007, DEFINEDBEHAVIOR-001, CXXTYPE-011
#include <limits>

verified unsigned zero_unsigned(unsigned x, unsigned d)
    ensures (result <= x)
{
    return x / d;
}

verified int zero_signed(int x, int d)
    expects (d >= 0)
    ensures (result == x)
{
    return x / d * d + x % d;
}

verified int least_over_minus_one(int x, int d)
    expects (d != 0)
    ensures (result == x)
{
    return x / d * d + x % d;
}

verified unsigned missing_remainder(unsigned x, unsigned d)
    expects (d > 0u)
    ensures (result == x)
{
    return x / d * d;
}

verified bool one_past(unsigned count, unsigned factor)
    expects (factor > 1u && count <= std::numeric_limits<unsigned>::max() / factor + 1u)
    ensures (!result)
{
    unsigned product = 0;
    return __builtin_mul_overflow(count, factor, &product);
}

// SPEC: ARITH-007, ARITH-009, DEFINEDBEHAVIOR-002, DEFINEDBEHAVIOR-003
verified unsigned short_group(unsigned total, unsigned width)
    expects (width != 0u && total >= width - 1u)
    ensures (result == total / (total / width))
{
    return total / (total / width);
}

verified int short_negative(int total, int width)
    expects (width > 0 && total <= 1 - width)
    ensures (result == 91 % (total / width))
{
    return 91 % (total / width);
}

verified int minus_one_group(int total, int width)
    expects (width > 0 && total <= -width)
    ensures (result == std::numeric_limits<int>::min() / (total / width))
{
    return std::numeric_limits<int>::min() / (total / width);
}

verified int wrong_remainder(int x, int d)
    expects (d > 0 && x / d == 1)
    ensures (result == x)
{
    return x % d;
}

law zero_integer(@Z x, @Z d)
    proves (x / d * d + x % d == x);

law zero_natural(@N x, @N d)
    proves (x / d * d + x % d == x);

// SPEC: ARITH-008. Each quotient permits exactly one value past
// the target's maximum at stride one.
verified int byte_one_past(unsigned count, unsigned stride)
    expects (stride != 0u && count <= 2147483648u / stride)
    ensures (result >= 0 && static_cast<unsigned>(result) == count * stride)
{
    return static_cast<int>(count * stride);
}

verified signed char tiny_one_past(unsigned count, unsigned stride)
    expects (stride != 0u && count <= 128u / stride)
    ensures (result >= 0 && static_cast<unsigned>(result) == count * stride)
{
    return stride * count;
}

verified long long wide_one_past(unsigned long long count, unsigned long long stride)
    expects (stride != 0ull && count <= 9223372036854775808ull / stride)
    ensures (result >= 0 && static_cast<unsigned long long>(result) == count * stride)
{
    const long long amount = count * stride;
    return amount;
}

verified short batch_one_past(unsigned count, unsigned stride)
    expects (stride != 0u && count <= 32768u / stride)
    ensures (result >= 0 && static_cast<unsigned>(result) == count * stride)
{
    short amount = 0;
    amount = count * stride;
    return amount;
}

int main() {
    return 0;
}
