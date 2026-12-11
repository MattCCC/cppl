// Refused twin of fixtures/equivalence/constructors.cpp (tests/negative/refused_twins.sh):
// the same program, except that the default constructor of Span claims a
// member it value-initializes to zero is one.
// Verified constructors erase to the constructors as written (SPEC.md ERASE-004,
// ABI-001, CLASS-013, CONTRACT-011). The contracts leave and nothing takes
// their place: each constructor keeps its signature, its mem-initializers as
// they are written and its body, and each class its members, default member
// initializers and layout. `constructors.reference.cpp` is this program erased
// by hand.
#include <cstdio>

type Percent = unsigned where (self <= 100u);

struct Gauge {
    Percent level;
    unsigned scale = 10u;

    verified explicit Gauge(unsigned value)
        expects (value <= 100u)
        ensures (level == value && scale == 10u)
        : level(value)
    {
    }
};

struct Span {
    unsigned low;
    unsigned high;

    verified Span(unsigned base, unsigned width)
        expects (base <= 1000u && width <= 1000u)
        ensures (low == base && high == base + width)
        : low(base), high(low + width)
    {
    }

    verified Span()
        ensures (low == 0u && high == 1u)
        : low{}, high{}
    {
    }
};

struct Counter {
    unsigned count;
    unsigned limit;

    verified Counter()
        ensures (count == 0u)
        : count(0u)
    {
    }
};

verified unsigned gauge_level(unsigned x)
    expects (x <= 100u)
    ensures (result == x * 10u)
{
    const Gauge gauge(x);
    return gauge.level * gauge.scale;
}

verified unsigned span_width(unsigned base)
    expects (base <= 100u)
    ensures (result == 7u)
{
    const Span span{base, 7u};
    const Span empty;
    return span.high - span.low + empty.high;
}

verified unsigned counted(unsigned limit)
    ensures (result == limit)
{
    Counter counter;
    counter.limit = limit;
    return counter.count + counter.limit;
}

int main() {
    std::printf("%u %u %u\n", gauge_level(4u), span_width(3u), counted(5u));
    return 0;
}
