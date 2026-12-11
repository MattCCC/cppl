// SPEC: CONSTRUCT-122, DECLCOVER-011, ARITH-008
// Claims a bit-field does not support: values past its width, read by value or
// through a pointer, a promotion by its declared type, a store of a value it
// cannot hold, an integer's or an enumerator's, and a write that changes the
// bit-field beside it.

struct Flags {
    unsigned ready : 1;
    unsigned count : 3;
    int delta : 4;
};

verified unsigned count_of(Flags flags)
    ensures (result <= 6u)
{
    return flags.count;
}

verified int delta_of(Flags flags)
    ensures (result >= -7)
{
    return flags.delta;
}

verified int below(Flags flags)
    ensures (result >= 0)
{
    return flags.count - 8;
}

verified unsigned nine()
    ensures (result == 9u)
{
    Flags flags{};
    flags.count = 9u;
    return flags.count;
}

verified void set_count(Flags& flags, unsigned value)
    ensures (flags.count == value)
{
    flags.count = value;
}

verified void set_delta(Flags& flags, int value)
    expects (value <= 7)
    ensures (flags.delta == value)
{
    flags.delta = value;
}

verified unsigned initialized()
    ensures (result == 1u)
{
    Flags flags{1u, 9u, 0};
    return flags.ready;
}

verified void neighbour(Flags& flags)
    ensures (flags.ready == 0u)
{
    flags.count = 1u;
}

verified unsigned pointed_count(const Flags* flags)
    expects (readable(flags))
    ensures (result <= 6u)
{
    return flags->count;
}

enum class Mode : unsigned char { Idle, Run, Halt };

struct Narrow {
    Mode mode : 1;
};

verified bool halted()
    ensures (result)
{
    Narrow narrow{};
    narrow.mode = Mode::Halt;
    return narrow.mode == Mode::Halt;
}

int main() {
    Flags flags{};
    return static_cast<int>(count_of(flags) + pointed_count(&flags));
}
