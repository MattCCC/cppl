// SPEC: CLASS-004, CLASS-019, CONTRACT-011, REFINEOBL-007
// A base, a member or an element no mem-initializer names is constructed all
// the same, where C++ constructs it: by its class's default constructor, whose
// default arguments are evaluated there, or by the constructor its default
// member initializer names. Each call owes the constructor's precondition, and
// the members that follow and the body read what its postcondition states.
struct Counter {
    unsigned count;
    unsigned step;

    verified Counter()
        ensures (count == 0u && step == 1u)
        : count(0u), step(1u)
    {}

    verified explicit Counter(unsigned from, unsigned by = 2u)
        ensures (count == from && step == by)
        : count(from), step(by)
    {}
};

struct Gauge {
    unsigned level;

    verified explicit Gauge(unsigned from = 4u)
        expects (from <= 8u)
        ensures (level == from)
        : level(from)
    {}
};

struct Switch {
    verified Switch()
        ensures (true)
    {}
};

struct Meter : Switch, Counter {
    Counter hits;
    Counter limit{9u};
    unsigned total;

    verified explicit Meter(unsigned value)
        ensures (count == 0u && step == 1u && hits.step == 1u && limit.count == 9u && limit.step == 2u &&
                 total == value)
        : total(value)
    {}

    verified Meter(unsigned value, unsigned from)
        ensures (count == from && hits.count == 0u && limit.count == 3u && total == value)
        : Counter(from), limit(3u), total(value)
    {}
};

struct Panel {
    Gauge gauges[2];
    Gauge spare;
    unsigned seen;

    verified Panel()
        ensures (gauges[0].level == 4u && gauges[1].level == 5u && spare.level == 4u && seen == 8u)
        : seen(gauges[0].level + gauges[1].level)
    {
        gauges[1].level = gauges[1].level + 1u;
    }
};

struct Station {
    Meter meter;
    Panel panel;

    verified explicit Station(unsigned value)
        ensures (meter.total == value && panel.seen == 8u)
        : meter(value)
    {}
};

verified unsigned measured(unsigned value)
    ensures (result == value)
{
    const Station station(value);
    return station.panel.seen == 8u ? station.meter.total : 0u;
}

int main() {
    const Meter meter(5u, 6u);
    const bool agree = measured(7u) == 7u && meter.count == 6u && meter.hits.step == 1u && meter.limit.step == 2u;
    return agree ? 0 : 1;
}
