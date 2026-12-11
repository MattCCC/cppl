// Refused twin of fixtures/constructors.cpp (tests/negative/refused_twins.sh): the same
// program, except that the default constructor of Counter claims a member it
// value-initializes to zero is one.
// SPEC: CONTRACT-011, CLASS-004, REFINEOBL-007, COVERAGE-055, DEFINEDBEHAVIOR-010
// User-provided constructors (`e2e/constructors.sh`). Each constructor is
// verified against its contract: its precondition over its parameters, its
// postcondition over the object it constructs. Its members are initialized in
// the order C++ runs: each mem-initializer in declaration order, then each
// default member initializer of a member none names, then the body. A caller
// owes the precondition and supposes the postcondition, and a member the
// constructor leaves indeterminate is owed a write before a read.

#include <cstdio>

type Percent = unsigned where (self <= 100u);

// A refined member owes its predicate where its mem-initializer gives it a
// value, and the precondition is what proves it.
struct Gauge {
    Percent level;
    unsigned scale = 10u;
    unsigned spare;

    verified explicit Gauge(unsigned value)
        expects (value <= 100u)
        ensures (level == value && scale == 10u && spare == value / 2u) : level(value) {
        spare = level / 2u;
    }

    verified unsigned scaled() const
        ensures (result == level * scale)
    {
        return level * scale;
    }
};

// A mem-initializer may read a member initialized before it, in declaration
// order, whatever order the initializers are written in.
struct Span {
    unsigned low;
    unsigned high;

    verified Span(unsigned base, unsigned width)
        expects (base <= 1000u && width <= 1000u)
        ensures (low == base && high == base + width) : low(base),
          high(low + width) {}
};

// A default constructor runs where the object is default-initialized, and a
// member it does not initialize stays indeterminate until the caller assigns
// it.
struct Counter {
    unsigned count;
    unsigned limit;

    verified Counter()
        ensures (count == 1u) : count{} {}
};

// Members of a member class are default-initialized when no mem-initializer
// names it: a default member initializer of its own class gives one a value,
// and the body writes the other.
struct Limits {
    unsigned floor = 1u;
    unsigned ceiling;
};

struct Window {
    Limits limits;
    unsigned slots[2];
    bool open;

    verified Window(unsigned top)
        ensures (limits.floor == 1u && limits.ceiling == top && slots[0] == 0u && slots[1] == top && !open) : open(false) {
        limits.ceiling = top;
        slots[0] = 0u;
        slots[1] = top;
    }
};

// A constructor defined outside its class is verified against the contract its
// declaration states, its members initialized by the definition's
// mem-initializers.
struct Reading {
    unsigned value;
    unsigned scale;

    verified explicit Reading(unsigned raw)
        expects (raw <= 1000u)
        ensures (value == raw && scale == 2u);
};

Reading::Reading(unsigned raw) : value(raw), scale(2u) {}

verified unsigned gauge_level(unsigned x)
    expects (x <= 100u)
    ensures (result == x)
{
    Gauge gauge(x);
    return gauge.level;
}

verified unsigned gauge_scaled(unsigned x)
    expects (x <= 50u)
    ensures (result == x * 10u + x / 2u)
{
    Gauge gauge{x};
    return gauge.scaled() + gauge.spare;
}

verified unsigned span_width(unsigned base)
    expects (base <= 100u)
    ensures (result == 7u)
{
    const Span span = Span(base, 7u);
    return span.high - span.low;
}

verified unsigned counted(unsigned limit)
    ensures (result == limit)
{
    Counter counter;
    counter.limit = limit;
    return counter.count + counter.limit;
}

verified unsigned window_sum(unsigned top)
    expects (top <= 1000u)
    ensures (result == 1u + top + top)
{
    Window window(top);
    const Window copy = window;
    return copy.limits.floor + copy.limits.ceiling + window.slots[1] + (window.open ? 1u : 0u);
}

verified unsigned reading_scaled(unsigned raw)
    expects (raw <= 1000u)
    ensures (result == raw * 2u)
{
    const Reading reading(raw);
    return reading.value * reading.scale;
}

int main() {
    std::printf("%u %u\n", gauge_level(40u), gauge_scaled(6u));
    std::printf("%u %u\n", span_width(3u), counted(4u));
    std::printf("%u %u\n", window_sum(5u), reading_scaled(21u));
    return 0;
}
