// SPEC: DEFINEDBEHAVIOR-011
// A packed class places its members without the gaps their types ask for. What
// a body does with such a member by its name is compiled for the place it lies
// in: reading and writing it, selecting an element, and copying an object that
// is only data.
#include <cstdio>

struct Inner {
    unsigned value;

    verified unsigned read() const
        ensures (result == value)
    {
        return value;
    }
};

struct __attribute__((packed)) Packed {
    char tag;
    unsigned number;
    unsigned values[2];
    Inner inner;
    unsigned narrow : 5;

    verified unsigned doubled() const
        expects (number <= 1000u)
        ensures (result == 2u * number)
    {
        return number + number;
    }
};

verified unsigned read(const unsigned& place)
    ensures (result == place)
{
    return place;
}

verified char read_tag(const char& place)
    ensures (result == place)
{
    return place;
}

verified void clear(unsigned& place)
    ensures (place == 0u)
{
    place = 0u;
}

verified unsigned by_name(unsigned given)
    expects (given < 1000u)
    ensures (result == given + 6u)
{
    Packed packed{'a', given, {1u, 2u}, {3u}, 0u};
    ++packed.number;
    packed.number += packed.values[0];
    packed.values[1] = packed.inner.value;
    packed.inner.value = 1u;
    return packed.number + packed.values[1] + (packed.inner.value > 0u ? 1u : packed.number);
}

// An object that is only data is copied by its bytes, wherever it lies.
verified unsigned copied(const Packed& packed, unsigned given)
    ensures (result == packed.inner.value && packed.inner.value == old(packed.inner.value))
{
    Packed mine = packed;
    const Inner inner = mine.inner;
    mine.inner = Inner{given};
    mine.inner = inner;
    return inner.read();
}

// So is one of a class whose members only have initializers of their own.
struct Preset {
    unsigned count = 3u;
};

#pragma pack(push, 1)
struct Frame {
    char tag;
    Preset held;
};
#pragma pack(pop)

verified unsigned held_of(const Frame& frame)
    ensures (result == frame.held.count)
{
    Frame mine = frame;
    const Preset held = mine.held;
    mine.held = held;
    return mine.held.count;
}

// The value of a member, its copy and a bit-field's temporary are objects of
// their own.
verified unsigned values_of(const Packed& packed)
    expects (packed.number <= 1000u)
    ensures (result == 2u * packed.number)
{
    unsigned number = packed.number;
    const unsigned& held = number;
    return read(static_cast<unsigned>(packed.number)) + read(+packed.number) + held - read(unsigned(packed.number));
}

// So is a choice between a member and a value.
verified unsigned chosen(const Packed& packed, bool held)
    ensures (result == (held ? packed.number : 3u))
{
    return read(held ? packed.number : 3u);
}

verified unsigned bits_of(const Packed& packed)
    ensures (result == packed.narrow)
{
    return read(packed.narrow);
}

// The object itself, a member that lies where its type allows and an element
// copied out of a member are aligned as their types ask.
verified unsigned object_of(const Packed& packed)
    expects (packed.number <= 1000u)
    ensures (result == 2u * packed.number)
{
    const Packed& same = packed;
    return same.doubled();
}

verified char tag_of(const Packed& packed)
    ensures (result == packed.tag)
{
    return read_tag(packed.tag);
}

verified unsigned elements_of(const Packed& packed)
    ensures (result == packed.values[1])
{
    const auto [first, second] = packed.values;
    return read(second);
}

struct __attribute__((packed, aligned(4))) Aligned {
    unsigned first;
    char tag;
    unsigned second;
};

verified unsigned first_of(Aligned aligned)
    ensures (result == 0u)
{
    clear(aligned.first);
    return aligned.first;
}

#pragma pack(push, 2)
struct Halves {
    unsigned short tag;
    unsigned number;
    unsigned short last;
};
#pragma pack(pop)

verified void clear_half(unsigned short& place)
    ensures (place == 0)
{
    place = 0;
}

verified unsigned short last_of(Halves halves)
    ensures (result == 0)
{
    clear_half(halves.last);
    return halves.last;
}

// An alias may state that what it designates is not aligned as its type is.
typedef unsigned Loose __attribute__((aligned(1)));

verified unsigned read_loose(const Loose& place)
    ensures (result == place)
{
    return place;
}

verified unsigned number_of(const Packed& packed)
    ensures (result == packed.number)
{
    const Loose& number = packed.number;
    return read_loose(packed.number) == number ? number : packed.number;
}

// Code in an unsafe block is not verified.
verified unsigned beside_unsafe(unsigned given)
    ensures (result == given)
{
    Packed packed{'a', given, {1u, 2u}, {3u}, 0u};
    unsafe {
        clear(packed.number);
    }
    return given;
}

int main() {
    const Packed packed{'t', 7u, {8u, 9u}, {10u}, 11u};
    std::printf("%u %u %u %u ", by_name(4u), copied(packed, 5u), values_of(packed), bits_of(packed));
    std::printf("%u %c %u %u ", object_of(packed), tag_of(packed), elements_of(packed), first_of({1u, 'b', 2u}));
    std::printf("%u %u %u ", static_cast<unsigned>(last_of({1, 2u, 3})), number_of(packed), beside_unsafe(12u));
    std::printf("%u %u %u\n", held_of({'f', {13u}}), chosen(packed, true), chosen(packed, false));
}
