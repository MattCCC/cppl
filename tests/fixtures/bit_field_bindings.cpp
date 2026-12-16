// SPEC: CONSTRUCT-112, CONSTRUCT-122, DECLCOVER-011, COVERAGE-009, ARITH-008
// A structured binding of a class with bit-fields (C++ [dcl.struct.bind]):
// each name designates the bit-field of the object a reference names, or of
// the copy a binding by value declares. A read through a name is the
// bit-field's value, promoted by its width as any read of it is, and a write
// through one is a store into the bit-field that owes that its width holds the
// value. The refused counterparts are driven by `negative/bit_field_bindings.sh`.

#include <cstdio>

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

verified unsigned low_of(unsigned x)
    expects (x < 16u)
    ensures (result == x)
{
    Bits bits{x, 0u};
    auto& [low, high] = bits;
    return low;
}

// A store through a reference's name reaches the original.
verified unsigned written(unsigned x)
    expects (x < 16u)
    ensures (result == x + 1u)
{
    Bits bits{0u, 1u};
    auto& [low, high] = bits;
    low = x;
    return bits.low + bits.high;
}

// A store through a copy's name leaves the original as it was, and the name
// reads the copy.
verified unsigned copied(unsigned x)
    expects (x < 16u)
    ensures (result == 3u)
{
    Bits bits{3u, 1u};
    auto [low, high] = bits;
    low = x;
    return bits.low;
}

verified unsigned copy_read(unsigned x)
    expects (x < 16u)
    ensures (result == x)
{
    Bits bits{3u, 1u};
    auto [low, high] = bits;
    low = x;
    return low;
}

// A read promotes by the width: `low + 1u` adds `low` promoted to `int`,
// converted to `unsigned`.
verified unsigned promoted(Bits bits)
    ensures (result == bits.low + 1u)
{
    const auto& [low, high] = bits;
    return low + 1u;
}

verified int sum(Bits bits)
    ensures (result == bits.low + bits.high && result <= 30)
{
    auto [low, high] = bits;
    return low + high;
}

verified void set_high(Bits& bits, unsigned x)
    expects (x < 16u)
    ensures (bits.high == x && bits.low == old(bits.low))
{
    auto& [low, high] = bits;
    high = x;
}

verified unsigned identity(const unsigned& value)
    ensures (result == value)
{
    return value;
}

// A `const` reference given a name bound to a bit-field binds a temporary
// holding its value (C++ [dcl.init.ref]).
verified unsigned through_temporary(Bits bits)
    ensures (result == bits.high)
{
    const auto& [low, high] = bits;
    return identity(high);
}

verified int flagged(Flags flags)
    ensures (result == (flags.ready && flags.mode == Mode::on ? flags.delta : 0))
{
    auto& [ready, mode, delta] = flags;
    if (ready && mode == Mode::on) {
        return delta;
    }
    return 0;
}

verified int signed_store(int x)
    expects (x >= -16 && x <= 15)
    ensures (result == x)
{
    Flags flags{false, Mode::off, 0};
    auto& [ready, mode, delta] = flags;
    delta = x;
    mode = Mode::standby;
    return flags.delta;
}

verified unsigned counted(unsigned n)
    expects (n < 16u)
    ensures (result == n)
{
    Bits bits{0u, 0u};
    auto& [low, high] = bits;
    for (unsigned i = 0u; i < n; i = i + 1u)
        invariant ((i <= n) && (bits.low == i))
    {
        low = i + 1u;
    }
    return bits.low;
}

// SPEC: ARITH-013
// An update through a name is the bit-field's: computed at `int`, as its width
// promotes it, and stored back into the width.
verified unsigned incremented(Bits bits)
    expects (bits.high < 15u)
    ensures (result == bits.high + 1u)
{
    auto [low, high] = bits;
    ++high;
    return high;
}

verified unsigned added(unsigned x)
    expects (x < 15u)
    ensures (result == x + 1u)
{
    Bits bits{x, 0u};
    auto& [low, high] = bits;
    low += 1u;
    return bits.low;
}

int main() {
    Bits bits{5u, 9u};
    set_high(bits, 12u);
    const Flags flags{true, Mode::on, -7};
    std::printf("%u %u %u %u %u %d %u %u %d %d %u %u %u\n", low_of(11u), written(14u), copied(9u), copy_read(9u),
                promoted(bits), sum(bits), bits.high, through_temporary(bits), flagged(flags), signed_store(-16),
                counted(15u), incremented(bits), added(14u));
    return 0;
}
