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

int main() {
    constexpr unsigned top = std::numeric_limits<unsigned>::max();
    return bounded(top, 1) == top && halved(top, 2) == top / 2 && !product_overflows(top, 7) &&
                   !scaled_overflows(top / 3, 3) && reconstruct(top, 7) == top && signed_reconstruct(-17, 3) == -17 &&
                   signed_reconstruct(17, -3) == 17 &&
                   signed_reconstruct(std::numeric_limits<int>::min(), 1) == std::numeric_limits<int>::min()
               ? 0
               : 1;
}
