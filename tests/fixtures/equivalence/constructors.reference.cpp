// `constructors.cpp`, erased by hand: every contract and the `verified`
// specifier removed, the refinement lowered to its base type, and nothing else
// changed.
#include <cstdio>

using Percent = unsigned;

struct Gauge {
    Percent level;
    unsigned scale = 10u;

    explicit Gauge(unsigned value) : level(value) {}
};

struct Span {
    unsigned low;
    unsigned high;

    Span(unsigned base, unsigned width) : low(base), high(low + width) {}

    Span() : low{}, high{} {}
};

struct Counter {
    unsigned count;
    unsigned limit;

    Counter() : count(0u) {}
};

unsigned gauge_level(unsigned x) {
    const Gauge gauge(x);
    return gauge.level * gauge.scale;
}

unsigned span_width(unsigned base) {
    const Span span{base, 7u};
    const Span empty;
    return span.high - span.low + empty.high;
}

unsigned counted(unsigned limit) {
    Counter counter;
    counter.limit = limit;
    return counter.count + counter.limit;
}

int main() {
    std::printf("%u %u %u\n", gauge_level(4u), span_width(3u), counted(5u));
    return 0;
}
