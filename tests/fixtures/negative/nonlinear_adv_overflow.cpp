// SPEC: ARITH-006, DEFINEDBEHAVIOR-001
// Products whose definedness the narrow types of their operands do not decide,
// attacked (SPEC.md ARITH-006; KERNEL.md 12). C++ promotes each operand below
// `int` -- a 16-bit bit-field, `char16_t`, `unsigned short`, an enumeration
// whose fixed type is `unsigned short`, a 17-bit signed or a 31-bit unsigned
// bit-field -- to `int`, where 65535 * 65535, (-65536)^2 and (2^31 - 1)^2
// overflow; INT_MIN * -1 and LLONG_MIN * -1 overflow; 46341^2 is past INT_MAX,
// 3037000500^2 past LLONG_MAX, (2^32 - 1)^2 past LLONG_MAX after a widening
// from `unsigned`; and a product widened after it is computed, or stored back
// to a narrow type, overflowed first. Each must be refused as an operation not
// shown to have defined behavior. The defined counterparts are in
// `nonlinear_adversarial.cpp`.
struct Bits {
    unsigned x : 16;
    unsigned y : 16;
    int s17 : 17;
    unsigned u31 : 31;
};

enum Wide : unsigned short { w0, w1 };

verified int bit_product(Bits b)
    ensures (result >= 0)
{
    return b.x * b.y;
}

verified int char16_product(char16_t a, char16_t b)
    ensures (result >= 0)
{
    return a * b;
}

verified int mixed_product(unsigned short a, char16_t b)
    ensures (result >= 0)
{
    return a * b;
}

verified int short_product(unsigned short a, unsigned short b)
    ensures (result >= 0)
{
    return a * b;
}

verified int enum_product(Wide a, Wide b)
    ensures (result >= 0)
{
    return a * b;
}

verified int signed_bits(Bits b)
    ensures (result >= 0)
{
    return b.s17 * b.s17;
}

verified int wide_bits(Bits b)
    ensures (result >= 0)
{
    return b.u31 * b.u31;
}

verified unsigned short stored_short(unsigned short s)
    ensures (true)
{
    const unsigned short r = s * s;
    return r;
}

verified int min_times_minus_one(int a, int b)
    expects (a >= -2147483647 - 1 && a <= 0 && b >= -1 && b <= 1)
    ensures (true)
{
    return a * b;
}

verified long long ll_min_times(long long a, long long b)
    expects (a >= -9223372036854775807LL - 1 && a <= 0 && b >= -1 && b <= 1)
    ensures (true)
{
    return a * b;
}

verified int square_edge(int a)
    expects (a >= -46341 && a <= 46341)
    ensures (result >= 0)
{
    return a * a;
}

verified long long wide_square(long long a)
    expects (a >= -3037000500LL && a <= 3037000500LL)
    ensures (result >= 0)
{
    return a * a;
}

verified long long widened_unsigned(unsigned u, unsigned v)
    ensures (result >= 0)
{
    return static_cast<long long>(u) * static_cast<long long>(v);
}

verified long long narrowed_late(int a, int b)
    ensures (true)
{
    return static_cast<long long>(a * b);
}
