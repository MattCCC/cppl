// SPEC: DEFINEDBEHAVIOR-011
// A reference, a pointer and a member function take what they are given to be
// aligned as its type asks. A member of a packed class is not, whatever the
// expression that names it, so what they do there is undefined.
#include <algorithm>
#include <optional>

verified unsigned read(const unsigned& place)
    ensures (result == place)
{
    return place;
}

struct Inner {
    unsigned value;

    verified unsigned read() const
        ensures (result == value)
    {
        return value;
    }
};

struct Base {
    unsigned below;
};

struct __attribute__((packed)) Packed {
    char tag;
    unsigned number;
    unsigned values[2];
    Inner inner;
    Inner inners[2];
    struct {
        unsigned hidden;
    };

    verified unsigned of_this() const
        ensures (result == number)
    {
        return ::read(number);
    }
};

struct __attribute__((packed)) Derived : Base {
    char tag;
};

struct __attribute__((packed)) Late {
    char tag;
    Derived derived;
};

struct Outer {
    Packed packed;
    unsigned after;
};

verified void clear(unsigned& place)
    ensures (place == 0u)
{
    place = 0u;
}

verified unsigned below(const Base& base)
    ensures (result == base.below)
{
    return base.below;
}

verified unsigned argument(const Packed& packed)
    ensures (result == packed.number)
{
    return read(packed.number);
}

verified unsigned written(Packed packed)
    ensures (result == 0u)
{
    clear(packed.values[1]);
    return packed.values[1];
}

verified unsigned local(const Packed& packed)
    ensures (result == packed.number)
{
    const unsigned& place = packed.number;
    return place;
}

verified unsigned object(const Packed& packed)
    ensures (result == packed.inner.value)
{
    return packed.inner.read();
}

verified unsigned element(const Packed& packed)
    ensures (result == packed.inners[1].value)
{
    return packed.inners[1].read();
}

verified unsigned part(const Packed& packed)
    ensures (result == packed.inner.value)
{
    return read(packed.inner.value);
}

verified unsigned whole_array(const Packed& packed)
    ensures (result == packed.values[0])
{
    const unsigned (&both)[2] = packed.values;
    return both[0];
}

verified unsigned captured(const Packed& packed)
    ensures (result == packed.number)
{
    const auto f = [&place = packed.number]() {
        return place;
    };
    return f();
}

verified unsigned inside_a_lambda(const Packed& packed)
    ensures (result == packed.number)
{
    const auto f = [&packed]() {
        return read(packed.number);
    };
    return f();
}

verified unsigned library(const Packed& packed)
    ensures (result >= packed.number)
{
    return std::max(packed.number, 3u);
}

verified unsigned constructed(const Packed& packed)
    ensures (result == packed.number)
{
    const std::optional<unsigned> held(packed.number);
    return *held;
}

verified unsigned anonymous(const Packed& packed)
    ensures (result == packed.hidden)
{
    return read(packed.hidden);
}

verified unsigned inherited(const Late& late)
    ensures (result == late.derived.below)
{
    return below(late.derived);
}

verified unsigned within(const Outer& outer)
    ensures (result == outer.after)
{
    return read(outer.packed.number) - read(outer.packed.number) + outer.after;
}

typedef unsigned Loose __attribute__((aligned(1)));

verified unsigned by_an_alias(const Loose& place)
    ensures (result == place)
{
    return read(place);
}

verified unsigned lowered()
    ensures (result == 5u)
{
    unsigned number __attribute__((aligned(1))) = 5u;
    return read(number);
}

struct __attribute__((packed)) Few {
    char tag;
    unsigned number;
};

verified unsigned bound_name(const Few& few)
    ensures (result == few.number)
{
    const auto& [tag, number] = few;
    return read(number);
}

verified unsigned chosen(const Packed& packed, unsigned other, bool first)
    ensures (result == (first ? packed.number : other))
{
    return read(first ? packed.number : other);
}

struct Tagged {
    char tag;
};

#pragma pack(push, 1)
struct __attribute__((aligned(4))) Second : Tagged, Base {};
#pragma pack(pop)

verified unsigned second_base(const Second& second)
    ensures (result == second.below)
{
    return below(second);
}
