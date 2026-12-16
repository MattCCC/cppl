// SPEC: CLASS-004, CONTRACT-011, EXPR-002, EXPR-020
// Each mem-initializer is a full-expression of its own, run in the order its
// member is declared: what it writes, the temporaries it makes, the braced
// lists it passes and the element it selects all come before the member takes
// its value, and a later initializer reads what an earlier one left.
#include <cstddef>

struct Range {
    unsigned low;
    unsigned high;

    verified Range(unsigned from, unsigned length)
        expects (from <= 100u && length <= 100u)
        ensures (low == from && high == from + length)
        : low(from), high(from + length)
    {}

    verified unsigned width() const
        expects (low <= high)
        ensures (result == high - low)
    {
        return high - low;
    }
};

struct Span {
    unsigned low;
    unsigned high;
};

verified unsigned distance(Span span)
    expects (span.low <= span.high)
    ensures (result == span.high - span.low)
{
    return span.high - span.low;
}

// A parameter the initializers write, whose value on entry the contract names.
struct Counter {
    unsigned before;
    unsigned after;
    unsigned last;

    verified explicit Counter(unsigned value)
        expects (value <= 50u)
        ensures (before == value && after == value + 2u && last == value + 5u)
        : before(value++), after(++value), last((value += 3u, value))
    {}
};

// A member already initialized may be written by the initializer of a later one.
struct Renumbered {
    unsigned first;
    unsigned second;

    verified explicit Renumbered(unsigned value)
        expects (value <= 50u)
        ensures (first == value + 1u && second == value)
        : first(value), second(first++)
    {}
};

struct Measured {
    unsigned width;
    unsigned gap;

    verified explicit Measured(unsigned from)
        expects (from <= 50u)
        ensures (width == 2u && gap == 4u)
        : width(Range(from, 2u).width()), gap(distance({from, from + 4u}))
    {}
};

struct Table {
    unsigned cells[3];
};

// The bound of an element selected at a term is owed where the initializer
// selects it.
struct Picked {
    unsigned cell;
    unsigned again;

    verified Picked(const Table& table, std::size_t at)
        expects (at < 3u)
        ensures (cell == again)
        : cell(table.cells[at]), again(table.cells[at])
    {}
};

int main() {
    const Counter counter(3u);
    const Renumbered renumbered(4u);
    const Measured measured(5u);
    const Picked picked(Table{{6u, 7u, 8u}}, 1u);
    const bool counted = counter.before == 3u && counter.after == 5u && counter.last == 8u;
    const bool written = renumbered.first == 5u && renumbered.second == 4u;
    const bool made = measured.width == 2u && measured.gap == 4u && picked.cell == 7u && picked.again == 7u;
    return counted && written && made ? 0 : 1;
}
