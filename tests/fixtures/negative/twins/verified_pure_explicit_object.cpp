// Refused twin of fixtures/verified_pure_explicit_object.cpp (tests/negative/refused_twins.sh):
// the same program, except that use_gauge applies tripled and raised to an
// object their preconditions do not cover.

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
    expects (g.level < 150u)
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
