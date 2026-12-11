// SPEC: ARITH-003, ARITH-006
// Product claims one step past what the ranges and the types give, attacked
// (SPEC.md ARITH-003, ARITH-006; KERNEL.md 12). Unsigned products wrap at 32
// and 64 bits -- of two, three and four factors, and in an order a common
// factor would keep without the wrap; an `int` converted to `unsigned` or
// `long` to `unsigned long` wraps before it multiplies; McCormick corners of
// mixed-sign ranges are exact; a square is zero at zero; a refinement, a
// 17-bit or 32-bit bit-field and an enumeration's fixed type bound a factor no
// further than they say; and a bound read before a write is stale after it.
// Each claim is false at some input and must be refused. The true
// counterparts are in `nonlinear_adversarial.cpp`.

type Small = unsigned where (self <= 70000u);
type Thousand = unsigned where (self <= 1000u);

struct Bits {
    unsigned x : 17;
    unsigned u32 : 32;
};

enum Wide : unsigned short { w0, w1 };

verified unsigned long long wraps64(unsigned long long x, unsigned long long y)
    expects (x < 8589934592ull && y < 8589934592ull && x >= 1ull && y >= 1ull)
    ensures (result >= x)
{
    return x * y;
}

verified unsigned wraps32(unsigned x, unsigned y)
    expects (x < 131072u && y < 131072u && x >= 1u && y >= 1u)
    ensures (result >= x)
{
    return x * y;
}

verified unsigned triple_wrap(unsigned a, unsigned b, unsigned c)
    expects (a >= 1u && b >= 1u && c >= 1u && a <= 2048u && b <= 2048u && c <= 2048u)
    ensures (result >= 1u)
{
    return a * b * c;
}

verified unsigned long long quadruple(unsigned long long a, unsigned long long b, unsigned long long c,
                                      unsigned long long d)
    expects (a >= 1ull && b >= 1ull && c >= 1ull && d >= 1ull && a <= 65536ull && b <= 65536ull && c <= 65536ull &&
            d <= 65536ull)
    ensures (result >= a)
{
    return a * b * c * d;
}

verified bool kept_order(unsigned a, unsigned b, unsigned c)
    expects (a <= b && b <= 2147483648u && c <= 2u)
    ensures (result)
{
    return a * c <= b * c;
}

verified bool kept_order64(unsigned long long a, unsigned long long b, unsigned long long c)
    expects (a <= b && b <= 9223372036854775808ull && c <= 2ull)
    ensures (result)
{
    return a * c <= b * c;
}

verified unsigned long long wide_wrap(unsigned long long a, unsigned long long b)
    expects (a >= 1ull && b >= 1ull && a <= 4294967296ull && b <= 4294967296ull)
    ensures (result >= 1ull)
{
    return a * b;
}

verified unsigned mixed(int a, unsigned b)
    expects (a >= -2 && a <= 2 && b <= 10u)
    ensures (result <= 20u)
{
    return a * b;
}

verified long long mixed_widened(int a, unsigned b)
    expects (a >= -1 && a <= 1 && b <= 2u)
    ensures (result >= -2 && result <= 2)
{
    return static_cast<long long>(a * b);
}

verified unsigned long long_mixed(long a, unsigned long b)
    expects (a >= -3 && a <= 3 && b >= 1u && b <= 3u)
    ensures (result <= 9u)
{
    return a * b;
}

verified int small_mixed_tight(signed char a, unsigned char b)
    ensures (result >= -32639)
{
    return a * b;
}

verified int corners_tight(int a, int b)
    expects (a >= -5 && a <= 3 && b >= -7 && b <= 2)
    ensures (result >= -20)
{
    return a * b;
}

verified int mc_cormick_wrong(int a, int b)
    expects (a >= -10 && a <= 10 && b >= -10 && b <= 10)
    ensures (result >= -99)
{
    return a * b;
}

verified int square_negative(int a)
    expects (a >= -1000 && a <= 1000)
    ensures (result > 0)
{
    return a * a;
}

verified int short_square(short a)
    ensures (result <= 1073741823)
{
    return a * a;
}

verified unsigned order_wrong(unsigned a, unsigned b, unsigned c)
    expects (a <= b && c <= 1000u && b <= 1000u)
    ensures (a * c < b * c)
{
    return 0u;
}

verified unsigned small_product(Thousand a, Thousand b)
    ensures (result <= 999999u)
{
    return a * b;
}

verified unsigned refined_product(Small a, Small b)
    ensures (result >= a || a == 0u || b == 0u)
{
    return a * b;
}

verified unsigned bit_bounded(Bits p, Bits q)
    ensures (result >= p.x || p.x == 0u || q.x == 0u)
{
    return static_cast<unsigned>(p.x) * static_cast<unsigned>(q.x);
}

verified unsigned full_bits(Bits b)
    ensures (result >= b.u32)
{
    return b.u32 * b.u32;
}

verified unsigned enum_small(Wide a)
    ensures (result <= 1u)
{
    return static_cast<unsigned>(a);
}

verified unsigned stale_bound(unsigned x)
    expects (x <= 100u)
    ensures (result <= 10000u)
{
    unsigned y = x;
    y = y + 70000u;
    return y * y;
}
