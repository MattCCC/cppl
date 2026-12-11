// SPEC: CONSTRUCT-112, EXPR-007, ARITH-006, DEFINEDBEHAVIOR-001
// Names bound to bit-fields, and `bool` calls used as integers, attacked where
// an operation is undefined or a claim is false (SPEC.md CONSTRUCT-112,
// EXPR-007, ARITH-006). A copy's name does not see a later write to the
// object; the second name is the second bit-field, not the first; a `bool`
// bit-field read through its name and promoted is 0 where it was
// initialized false; a loop writing through a name leaves the counter where
// the claim is not. 16 stored through the name of an unsigned 4-bit or a
// signed 5-bit bit-field, and an enumerator of value 4 through the name of a
// 2-bit one, do not fit; an increment through the name of a signed 32-bit
// bit-field overflows at `INT_MAX` and through an unsigned one wraps. A
// `bool` call is a divisor that is zero where `x` is zero, and `(b + 1) * y`
// overflows `int`. Each is refused. The true counterparts are in
// `conditions_adversarial.cpp`.

verified bool positive(unsigned x)
    ensures (result == (x > 0u))
{
    return x > 0u;
}

enum class Mode : unsigned { off = 0u, on = 1u, standby = 2u };

struct Bits {
    unsigned low : 4;
    unsigned high : 4;
};

struct Flags {
    bool ready : 1;
    Mode mode : 2;
    int delta : 5;
};

struct Wide {
    int s : 32;
    unsigned u : 32;
};

verified unsigned copy_later_write(unsigned x)
    expects (x < 16u)
    ensures (result == x)
{
    Bits bits{0u, 0u};
    auto [low, high] = bits;
    bits.low = x;
    return low;
}

verified unsigned swapped(unsigned x)
    expects (x < 16u)
    ensures (result == x)
{
    Bits bits{x, 0u};
    auto& [low, high] = bits;
    return high;
}

verified int ready_read(bool b)
    ensures (result == 1)
{
    Flags flags{b, Mode::off, 0};
    auto& [ready, mode, delta] = flags;
    return ready + 0;
}

verified unsigned looped(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    Bits bits{0u, 0u};
    auto& [low, high] = bits;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && low <= 15u)
        decreases (n - i)
    {
        i = i + 1u;
        low = (low + 1u) % 16u;
    }
    return 0u;
}

verified unsigned too_wide(unsigned x)
    ensures (true)
{
    Bits bits{0u, 0u};
    auto& [low, high] = bits;
    low = 16u;
    return bits.low;
}

verified int signed_store(int x)
    ensures (true)
{
    Flags flags{false, Mode::off, 0};
    auto& [ready, mode, delta] = flags;
    delta = 16;
    return flags.delta;
}

verified unsigned enum_store(unsigned x)
    ensures (true)
{
    Flags flags{false, Mode::off, 0};
    auto& [ready, mode, delta] = flags;
    mode = static_cast<Mode>(4u);
    return static_cast<unsigned>(flags.mode);
}

verified int signed_increment(int x)
    ensures (true)
{
    Wide w{x, 0u};
    auto& [s, u] = w;
    ++s;
    return w.s;
}

verified unsigned unsigned_increment(unsigned x)
    ensures (result > x)
{
    Wide w{0, x};
    auto& [s, u] = w;
    ++u;
    return w.u;
}

verified unsigned divided(unsigned x)
    ensures (true)
{
    return 10u / positive(x);
}

verified int doubled(unsigned x, int y)
    expects (y >= 0)
    ensures (true)
{
    return (positive(x) + 1) * y;
}
