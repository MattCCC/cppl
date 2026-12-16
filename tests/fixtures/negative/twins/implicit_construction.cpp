// SPEC: CLASS-004, CLASS-019, CONTRACT-011
// A member no mem-initializer names is constructed by its class's default
// constructor, whose precondition its default argument must meet: 9 does not.
struct Gauge {
    unsigned level;

    verified explicit Gauge(unsigned from = 9u)
        expects (from <= 8u)
        ensures (level == from)
        : level(from)
    {}
};

struct Panel {
    Gauge gauge;
    unsigned seen;

    verified explicit Panel(unsigned value)
        ensures (seen == value)
        : seen(value)
    {}
};

int main() {
    const Panel panel(8u);
    return panel.seen == 8u ? 0 : 1;
}
