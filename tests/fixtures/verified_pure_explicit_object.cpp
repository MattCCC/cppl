// SPEC: PURE-008, SPECEXPR-003, CLASS-003
// A verified pure member function with an explicit object parameter (C++23),
// whose contract states a precondition over that object, applied in another
// function's postcondition and in a law. Each application owes the
// precondition at the object it is made on.

#include <cstdio>

struct Gauge {
    unsigned level;

    verified pure unsigned tripled(this Gauge self)
        expects (self.level < 100u)
        ensures (result == 3u * self.level)
    {
        return 3u * self.level;
    }

    verified pure unsigned raised(this Gauge self, unsigned by)
        expects (self.level < 100u && by < 100u)
        ensures (result == self.level + by)
    {
        return self.level + by;
    }
};

verified unsigned use_gauge(Gauge g)
    expects (g.level < 50u)
    ensures (result == g.tripled() + g.raised(1u))
{
    return g.level * 4u + 1u;
}

law tripled_bounded(Gauge g)
    proves (g.level < 100u ==> g.tripled() < 300u);

int main() {
    const Gauge gauge{5u};
    std::printf("%u %u\n", gauge.tripled(), use_gauge(gauge));
    return 0;
}
