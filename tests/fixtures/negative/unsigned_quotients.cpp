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

law zero_integer(@Z x, @Z d)
    proves (x / d * d + x % d == x);

law zero_natural(@N x, @N d)
    proves (x / d * d + x % d == x);

int main() {
    return 0;
}
