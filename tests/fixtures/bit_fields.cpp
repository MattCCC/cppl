// SPEC: CONSTRUCT-122, DECLCOVER-011, MEM-007, ARITH-008, EDGECASE-061
//
// Bit-fields of the program's own structs in verified bodies: each holds the
// values of its width and promotes by it, a store owes that the bit-field holds
// the value, and a struct of them is initialized, copied, passed, returned and
// written through a reference member by member. Each contract is proven, and
// main prints what was proven next to what ordinary code does with a value a
// bit-field cannot hold.
#include <cstdio>

enum class Mode : unsigned char { Idle, Run, Halt };

struct Flags {
    unsigned ready : 1;
    unsigned count : 3;
    int delta : 4;
    Mode mode : 2;
    bool armed : 1;
    unsigned wide : 32;
};

// A read holds only the values of its width.
verified unsigned count_of(Flags flags)
    ensures (result <= 7u)
{
    return flags.count;
}

verified int delta_of(const Flags& flags)
    ensures (result >= -8 && result <= 7)
{
    return flags.delta;
}

// A 3-bit unsigned bit-field promotes to int, as its width decides, so
// subtracting more than it holds is negative rather than a wrapped unsigned.
verified int below(Flags flags)
    ensures (result < 0)
{
    return flags.count - 8;
}

// A store through a reference owes that the bit-field holds the value, and
// leaves the bit-field beside it as it was.
verified void set_count(Flags& flags, unsigned value)
    expects (value <= 7u)
    ensures (flags.count == value && flags.ready == old(flags.ready) && flags.delta == old(flags.delta))
{
    flags.count = value;
}

verified void set_delta(Flags& flags, int value)
    expects (value >= -8 && value <= 7)
    ensures (flags.delta == value && flags.count == old(flags.count))
{
    flags.delta = value;
}

// The value stored is the one assigned, reduced by nothing: `count + 1` is
// owed to fit, here by the precondition.
verified void advance(Flags& flags)
    expects (flags.count < 7u)
    ensures (flags.count == old(flags.count) + 1u)
{
    flags.count = flags.count + 1u;
}

verified void halt(Flags& flags)
    ensures (flags.mode == Mode::Halt && flags.armed == old(flags.armed))
{
    flags.mode = Mode::Halt;
}

// Aggregate initialization stores each initializer into its bit-field.
verified Flags make(unsigned count)
    expects (count <= 7u)
    ensures (result.count == count && result.ready == 1u && result.delta == -3 && result.mode == Mode::Run &&
             result.armed && result.wide == 4000000000u)
{
    Flags flags{1u, count, -3, Mode::Run, true, 4000000000u};
    return flags;
}

// Value initialization stores zero into each.
verified unsigned cleared()
    ensures (result == 0u)
{
    Flags flags{};
    return flags.count + flags.ready;
}

// A copy holds what its source held, member by member.
verified Flags copied(const Flags& flags)
    ensures (result.count == flags.count && result.delta == flags.delta && result.mode == flags.mode)
{
    Flags copy = flags;
    return copy;
}

verified bool same_count(Flags a, Flags b)
    ensures (result == (a.count == b.count))
{
    return a.count == b.count;
}

// A caller relies on the callee's contract for the bit-field it writes.
verified unsigned bumped()
    ensures (result == 5u)
{
    Flags flags{0u, 4u, 0, Mode::Idle, false, 0u};
    set_count(flags, 5u);
    return flags.count;
}

// Through a pointer the caller shows may be read and written, a store owes the
// same, and the read after it is the value stored.
verified unsigned through_pointer(Flags* flags, unsigned value)
    expects (readable(flags) && writable(flags) && value <= 7u)
    ensures (result == value)
{
    flags->count = value;
    return flags->count;
}

// A const reference to a bit-field binds a temporary holding its value, which a
// later store to the bit-field leaves alone.
verified unsigned held(Flags flags)
    ensures (result == flags.count)
{
    const unsigned& before = flags.count;
    flags.count = 0u;
    return before;
}

// An unnamed bit-field is not a member: it holds no value, and an aggregate
// initializer gives the members after it theirs.
struct Packed {
    unsigned low : 3;
    unsigned : 0;
    unsigned high : 3;
};

verified unsigned packed_high(unsigned high)
    expects (high <= 7u)
    ensures (result == high + 1u)
{
    Packed packed{1u, high};
    packed.low = 0u;
    return packed.high + 1u;
}

// The members of the implicit object, written by a member function.
struct Counter {
    unsigned ticks : 4;
    unsigned laps : 4;

    verified void tick()
        expects (ticks < 15u)
        ensures (ticks == old(ticks) + 1u && laps == old(laps))
    {
        ticks = ticks + 1u;
    }

    verified unsigned total() const
        ensures (result <= 30u)
    {
        return ticks + laps;
    }
};

// SPEC: REFINE-055, REFINE-060. Predicates see the declared type.
type Small = unsigned where (self < 4u);
type Negative = int where (self < 0);

struct Gauge {
    Small level : 3;
    Negative change : 4;

    verified unsigned read_level() const
        ensures (result < 4u)
    {
        return level;
    }
};

verified int read_change(Gauge gauge)
    ensures (result < 0 && result == gauge.change)
{
    return gauge.change;
}

verified unsigned adjust(Gauge& gauge, unsigned value)
    expects (value < 4u)
    ensures (result == value && gauge.level == value && gauge.change == -8)
{
    auto& [level, change] = gauge;
    level = value;
    change = -8;
    return level;
}

verified int adjusted()
    ensures (result == -8)
{
    Gauge gauge{0, -1};
    adjust(gauge, 3u);
    return read_change(gauge);
}

// Padding changes neither the value domain nor a neighbouring member.
struct Padded {
    unsigned char code : 9;
    bool enabled : 2;
    signed char delta : 10;

    verified unsigned read() const
        ensures (result <= 255u)
    {
        return code;
    }
};

verified int padded(Padded value)
    ensures (result == -128)
{
    auto& [code, enabled, delta] = value;
    code = 255;
    enabled = true;
    delta = -128;
    return enabled && code == 255 ? delta : 0;
}

// Ordinary code stores what C++ leaves to the implementation, which Clang
// reduces to the width; a verified body may not rely on it.
void overflow(Flags& flags, unsigned value) {
    flags.count = value;
}

int main() {
    if (adjusted() != -8)
        return 2;
    Padded wide{255, false, 0};
    if (padded(wide) != -128 || wide.read() != 255u)
        return 1;
    Flags flags = make(6u);
    set_delta(flags, -8);
    advance(flags);
    halt(flags);
    Counter counter{14u, 3u};
    counter.tick();
    Flags other = copied(flags);
    overflow(other, 9u);
    Flags third{};
    const unsigned pointed = through_pointer(&third, 3u);
    std::printf("%u %d %d %u %d %u %u %u %u %u %u %u %u %u\n", count_of(flags), delta_of(flags), below(flags),
                static_cast<unsigned>(flags.mode), flags.armed ? 1 : 0, cleared(), bumped(), held(flags),
                counter.total(), same_count(flags, other) ? 1u : 0u, static_cast<unsigned>(other.count), flags.wide,
                packed_high(6u), pointed);
}
