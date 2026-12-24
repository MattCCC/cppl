// SPEC: DEFINEDBEHAVIOR-011, R.16
// A constructor and a destructor take the object they work on to be aligned as
// its class asks. A part of a packed object is not, whoever writes the call: a
// constructor that initializes it, a braced list, or the end of its lifetime.
#include <optional>

verified unsigned read(const unsigned& place)
    ensures (result == place)
{
    return place;
}

struct Counted {
    unsigned count;

    verified explicit Counted(unsigned given)
        ensures (count == given)
        : count(given)
    {}
};

struct Ending {
    unsigned count;

    verified ~Ending()
        expects (count < 10u)
    {}
};

struct Preset {
    unsigned count = 3u;
};

#pragma pack(push, 1)
struct Holder {
    char tag;
    Counted counted;

    verified explicit Holder(unsigned given)
        ensures (counted.count == given)
        : tag('a'), counted(given)
    {}
};

struct Derived : Counted {
    char tag;

    verified explicit Derived(unsigned given)
        ensures (count == given)
        : Counted(given), tag('a')
    {}
};

struct Listed {
    char tag;
    Counted counted[2];
};

struct Ended {
    char tag;
    Ending ending;
};

struct Boxed {
    char tag;
    std::optional<unsigned> number;
};

struct Frame {
    char tag;
    Preset held;
    unsigned values[2];
};
#pragma pack(pop)

verified unsigned made()
    ensures (result == 1u)
{
    const Holder holder(1u);
    return holder.counted.count;
}

verified unsigned listed()
    ensures (result == 2u)
{
    const Listed holder{'a', {Counted(1u), Counted(2u)}};
    return holder.counted[1].count;
}

verified unsigned ended()
    ensures (result == 1u)
{
    const Ended holder{'a', {1u}};
    return holder.ending.count;
}

verified unsigned boxed()
    ensures (result == 1u)
{
    const Boxed holder{'a', 1u};
    return 1u;
}

verified unsigned preset()
    ensures (result == 3u)
{
    const Frame frame{'a', Preset(), {1u, 2u}};
    return frame.held.count;
}

constexpr Frame shared{'a', {5u}, {1u, 2u}};

verified unsigned with_default(const unsigned& place = shared.values[1])
    ensures (result == place)
{
    return place;
}

verified unsigned left_out()
    ensures (result == 2u)
{
    return with_default();
}

verified unsigned generic(const Frame& frame)
    ensures (result == frame.values[0])
{
    const auto f = [](const auto& given) {
        return read(given.values[0]);
    };
    return f(frame);
}

verified unsigned ranged(const Frame& frame)
    ensures (result == 0u)
{
    for (const unsigned value : frame.values) {
        if (value == 7u) {
            return 0u;
        }
    }
    return 0u;
}
