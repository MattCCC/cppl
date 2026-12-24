// SPEC: CLASS-004, CLASS-015, CLASS-019, CONTRACT-011, STORAGE-007
// Verified constructors that take their parameters as any function does
// (`e2e/constructors.sh`): an enumeration, a record, an array and an optional
// by value, and a scalar and a record by reference to const. A member of class
// type takes its whole value from a parameter, from another member or from a
// call. What a reference parameter designates is no part of the object under
// construction, so it keeps its value through the writes of the members.

#include <array>
#include <cstdio>
#include <optional>

enum class Unit : unsigned { metre = 0u, foot = 1u };

struct Pair {
    unsigned first;
    unsigned second;
};

verified Pair swapped(Pair given)
    ensures (result.first == given.second && result.second == given.first)
{
    const Pair other{given.second, given.first};
    return other;
}

struct Span {
    Pair low;
    Pair high;

    verified explicit Span(Pair both)
        ensures (low.first == both.first && low.second == both.second && high.first == both.first)
        : low(both), high(low)
    {}

    verified Span(const Pair& from, unsigned width)
        expects (from.first <= 1000u && width <= 1000u)
        ensures (low.second == from.second && high.first == from.first + width)
        : low(from), high{low.first + width, low.second}
    {}
};

struct Mirror {
    Pair kept;
    Pair turned;

    verified explicit Mirror(const Pair& given)
        ensures (kept.first == given.first && turned.first == given.second)
        : kept(given), turned(swapped(kept))
    {}
};

struct Larger {
    Pair kept;

    verified Larger(Pair one, Pair other)
        ensures (kept.first >= one.first && kept.first >= other.first)
        : kept(one.first < other.first ? other : one)
    {}
};

struct Origin {
    unsigned at;

    verified explicit Origin(const unsigned& start)
        ensures (at == old(start))
        : at(start)
    {}
};

// A base initializer reads a parameter's member, and copies a parameter whole.
struct Marker : Origin {
    Unit unit;

    verified Marker(const Pair& from, Unit measured)
        ensures (at == from.second && unit == measured)
        : Origin(from.second), unit(measured)
    {}
};

struct Framed : Span {
    unsigned border;

    verified Framed(Pair both, const unsigned& width)
        ensures (low.first == both.first && border == width)
        : Span(both), border(width)
    {}
};

struct Level {
    unsigned held;

    verified explicit Level(std::optional<unsigned> given)
        expects (given.has_value())
        ensures (held == *given)
        : held(*given)
    {}
};

struct Total {
    unsigned sum;

    verified explicit Total(std::array<unsigned, 2> parts)
        expects (parts[0] <= 1000u && parts[1] <= 1000u)
        ensures (sum == parts[0] + parts[1])
        : sum(parts[0] + parts[1])
    {}
};

verified unsigned spanned(unsigned start)
    expects (start <= 100u)
    ensures (result == start + start + 5u)
{
    const Pair from{start, 7u};
    const Span whole(from);
    const Span wide(from, 5u);
    return whole.high.first + wide.high.first;
}

verified unsigned mirrored(const Pair& given)
    ensures (result == given.second)
{
    const Mirror mirror(given);
    return mirror.turned.first;
}

verified unsigned larger()
    ensures (result >= 9u)
{
    const Larger larger(Pair{4u, 1u}, Pair{9u, 2u});
    return larger.kept.first;
}

verified bool marked(unsigned at)
    ensures (result == true)
{
    const Pair from{0u, at};
    const Marker marker(from, Unit::foot);
    return marker.at == at && marker.unit == Unit::foot;
}

verified unsigned framed(unsigned width)
    ensures (result == width)
{
    const Framed frame(Pair{1u, 2u}, width);
    return frame.border;
}

verified unsigned levelled(unsigned given)
    ensures (result == given)
{
    const std::optional<unsigned> held = given;
    const Level level(held);
    return level.held;
}

verified unsigned totalled(unsigned part)
    expects (part <= 1000u)
    ensures (result == part + 3u)
{
    const std::array<unsigned, 2> parts{part, 3u};
    const Total total(parts);
    return total.sum;
}

int main() {
    std::printf("%u %u %u\n", spanned(4u), mirrored(Pair{1u, 8u}), larger());
    std::printf("%d %u %u %u\n", marked(6u) ? 1 : 0, framed(3u), levelled(12u), totalled(5u));
    return 0;
}
