// SPEC: CLASS-019, CONTRACT-011, CONTRACTCOMP-002, EDGECASE-038, R.16
// The arguments of a delegating and of a base initializer are evaluated before
// any member of the object is initialized, in an order C++ leaves open. Each
// may read the constructor's own parameters and constants, and call functions
// that write nothing and run on no object, written there or supplied by a
// default argument: a called function owes its precondition there and is
// supposed to return what its contract states. Every constructor below is
// proven; the refused counterparts are driven by `negative/constructors.sh`.
#include <cstdio>

constexpr unsigned kOrigin = 3u;
const unsigned kStep = 2u;

namespace scale {
inline constexpr unsigned kLimit = 9u;
}

verified unsigned next(unsigned value)
    expects (value < 8u)
    ensures (result == value + 1u)
{
    return value + 1u;
}

pure unsigned twice(unsigned value) {
    return value * 2u;
}

struct Scale {
    unsigned factor;
    unsigned offset;
    unsigned step;

    verified static unsigned unit()
        ensures (result == 1u)
    {
        return 1u;
    }

    // The defaults read two constants and call a verified and a pure function.
    verified explicit Scale(unsigned by, unsigned from = next(kOrigin), unsigned width = twice(kStep))
        expects (from < scale::kLimit)
        ensures (factor == by && offset == from && step == width)
        : factor(by), offset(from), step(width)
    {}

    verified Scale()
        ensures (factor == 1u && offset == 4u && step == 4u)
        : Scale(unit())
    {}

    // Written arguments, the calls of one nested in another's.
    verified Scale(unsigned low, bool raised)
        expects (low < 4u)
        ensures (factor == low + 2u && offset == (raised ? 3u : 4u) && step == 18u)
        : Scale(next(next(low)), raised ? kOrigin : next(kOrigin), twice(scale::kLimit))
    {}
};

struct Ruler : Scale {
    unsigned marks;

    verified explicit Ruler(unsigned by)
        expects (by < 8u)
        ensures (factor == by + 1u && offset == 4u && step == 4u && marks == 1u)
        : Scale(next(by)), marks(1u)
    {}
};

verified unsigned defaulted()
    ensures (result == 9u)
{
    const Scale scale;
    return scale.factor + scale.offset + scale.step;
}

verified unsigned written(unsigned low)
    expects (low < 4u)
    ensures (result == low + 23u)
{
    const Scale scale(low, true);
    return scale.factor + scale.offset + scale.step;
}

verified unsigned based(unsigned by)
    expects (by < 8u)
    ensures (result == by + 10u)
{
    const Ruler ruler(by);
    return ruler.factor + ruler.offset + ruler.step + ruler.marks;
}

int main() {
    std::printf("%u %u %u\n", defaulted(), written(2u), based(5u));
    return 0;
}
