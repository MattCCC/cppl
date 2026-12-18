// SPEC: ARITH-006, ARITH-007, DEFINEDBEHAVIOR-001, CXXTYPE-011
#include <limits>

verified unsigned bounded(unsigned x, unsigned d)
    expects (d > 0u)
    ensures (result <= x)
{
    return x / d;
}

verified unsigned halved(unsigned x, unsigned d)
    expects (d >= 2u)
    ensures (result <= x / 2u)
{
    return x / d;
}

verified bool product_overflows(unsigned x, unsigned d)
    expects (d > 0u)
    ensures (!result)
{
    unsigned product = 0;
    return __builtin_mul_overflow(x / d, d, &product);
}

verified bool scaled_overflows(unsigned count, unsigned factor)
    expects (factor > 0u && count <= std::numeric_limits<unsigned>::max() / factor)
    ensures (!result)
{
    unsigned product = 0;
    return __builtin_mul_overflow(count, factor, &product);
}

verified unsigned reconstruct(unsigned x, unsigned d)
    expects (d > 0u)
    ensures (result == x && x / d * d <= x && x - x / d * d == x % d)
{
    return x / d * d + x % d;
}

verified int signed_reconstruct(int x, int d)
    expects (d != 0 && (x != std::numeric_limits<int>::min() || d != -1))
    ensures (result == x)
{
    return x / d * d + x % d;
}

// SPEC: ARITH-007, ARITH-009, DEFINEDBEHAVIOR-002
verified unsigned group_size(unsigned total, unsigned width)
    expects (width != 0u && total >= width)
    ensures (result == total / (total / width))
{
    const unsigned count = total / width;
    return total / count;
}

verified unsigned full_groups(unsigned total, unsigned width)
    expects (width != 0u && total >= width)
    ensures (result > 0u)
{
    return total / width;
}

verified int negative_groups(int total, int width)
    expects (width > 0 && total <= -width)
    ensures (result <= -1)
{
    return total / width;
}

verified int signed_rest(int total, int width)
    expects (width > 0 && total <= -width)
    ensures (result == 91 % (total / width))
{
    return 91 % (total / width);
}

verified int whole_remainder(int x, int d)
    expects (d > 0 && x / d == 0)
    ensures (result == x)
{
    return x % d;
}

law integer_reconstruct(@Z x, @Z d)
    expects (d != 0)
    proves (x / d * d + x % d == x);

law natural_reconstruct(@N x, @N d)
    expects (d > 0)
    proves (x / d * d + x % d == x);

law integer_divisors(@Z x, @Z d)
    expects (x <= 0 && d >= 2)
    proves (x / 2 <= x / d);

law natural_divisors(@N x, @N d)
    expects (d >= 2)
    proves (x / d <= x / 2);

// SPEC: ARITH-008. The guarded product crosses an explicit cast,
// a return, an initialization and an assignment to a signed type.
verified int byte_count(unsigned count, unsigned stride)
    expects (stride != 0u && count <= 2147483647u / stride)
    ensures (result >= 0 && static_cast<unsigned>(result) == count * stride)
{
    return static_cast<int>(count * stride);
}

verified signed char tiny_count(unsigned count, unsigned stride)
    expects (stride != 0u && count <= 127u / stride)
    ensures (result >= 0 && static_cast<unsigned>(result) == count * stride)
{
    return stride * count;
}

verified long long wide_count(unsigned long long count, unsigned long long stride)
    expects (stride != 0ull && count <= 9223372036854775807ull / stride)
    ensures (result >= 0 && static_cast<unsigned long long>(result) == count * stride)
{
    const long long amount = count * stride;
    return amount;
}

verified short batch_count(unsigned count, unsigned stride)
    expects (stride != 0u && count <= 32767u / stride)
    ensures (result >= 0 && static_cast<unsigned>(result) == count * stride)
{
    short amount = 0;
    amount = count * stride;
    return amount;
}

int main() {
    constexpr unsigned top = std::numeric_limits<unsigned>::max();
    if (byte_count(2147483647u, 1u) != 2147483647 || byte_count(0u, top) != 0 ||
        wide_count(9223372036854775807ull, 1) != 9223372036854775807LL || wide_count(0, ~0ull) != 0 ||
        batch_count(1, 32767) != 32767 || batch_count(32767 / 123, 123) != 32767 - 32767 % 123) {
        return 3;
    }
    for (unsigned stride = 1; stride <= 256; ++stride) {
        const unsigned count = 127u / stride;
        if (tiny_count(count, stride) != static_cast<int>(127u - 127u % stride)) {
            return 4;
        }
    }
    if (group_size(9, 9) != 9 || group_size(top, 1) != 1 || full_groups(17, 8) != 2 || negative_groups(-17, 8) != -2 ||
        negative_groups(-8, 8) != -1 || signed_rest(-17, 8) != 1 || whole_remainder(-7, 8) != -7 ||
        whole_remainder(7, 8) != 7) {
        return 2;
    }
    return bounded(top, 1) == top && halved(top, 2) == top / 2 && !product_overflows(top, 7) &&
                   !scaled_overflows(top / 3, 3) && reconstruct(top, 7) == top && signed_reconstruct(-17, 3) == -17 &&
                   signed_reconstruct(17, -3) == 17 &&
                   signed_reconstruct(std::numeric_limits<int>::min(), 1) == std::numeric_limits<int>::min()
               ? 0
               : 1;
}
