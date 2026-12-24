// SPEC: CLASS-004, CLASS-005, CLASS-015, CLASS-016, CLASS-017, CLASS-019, CLASS-020, CLASS-021
// SPEC: CONTRACT-011, CONTRACT-012, CONTRACT-014
// Classes deriving from a polymorphic base that has members, constructors and a
// virtual destructor. The base's constructor is called as any other base's is,
// and while it runs, as while a destructor does, the object has the class of
// that constructor as its dynamic type, so a virtual call runs that class's
// function. So does one on a variable, a parameter passed by value or a member,
// whose dynamic type its declaration shows, whatever another unit declares. A
// verified virtual destructor is the one the class of each object destroyed
// names, checked against the one it overrides.
#include <cstdio>

struct Shape {
    unsigned tag;

    verified explicit Shape(unsigned named)
        expects (named < 100u)
        ensures (tag == named)
        : tag(named)
    {}

    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;

    verified unsigned label() const
        ensures (result == tag)
    {
        return tag;
    }
};

struct Square : Shape {
    unsigned width;

    verified Square(unsigned named, unsigned across)
        expects (named < 100u && across < 100u)
        ensures (tag == named && width == across)
        : Shape(named), width(across)
    {}

    verified unsigned sides() const override
        ensures (result == 4u)
    {
        return 4u;
    }
};

// Another unit may derive from `Square` and override `sides`; no object of
// such a class is the local.
verified unsigned known(unsigned named, unsigned across)
    expects (named < 100u && across < 100u)
    ensures (result == 4u + across + named)
{
    Square square(named, across);
    return square.sides() + square.width + square.label();
}

struct Frame {
    Square inner;
    unsigned pad;
};

verified unsigned through_member(Frame frame)
    ensures (result == 4u)
{
    return frame.inner.sides();
}

struct Dial {
    unsigned at;

    virtual verified unsigned step() const
        ensures (result == 3u)
    {
        return 3u;
    }

    verified explicit Dial(unsigned start)
        expects (start < 100u)
        ensures (at == start + 3u)
        : at(start)
    {
        at = at + step();
    }
};

namespace {

struct Meter {
    unsigned reading;

    virtual verified unsigned scale() const noexcept
        ensures (result == 2u)
    {
        return 2u;
    }

    // Called on the object under construction, its dispatched call reaches
    // `Meter::scale`, whose contract every override keeps.
    verified unsigned adjusted() const
        ensures (result == reading + 2u)
    {
        return reading + scale();
    }

    verified explicit Meter(unsigned value)
        expects (value < 100u)
        ensures (reading == value + 2u)
        : reading(value)
    {
        reading = adjusted();
    }

    verified virtual ~Meter()
        expects (reading < 1000u)
        ensures (old(reading) < 1000u)
    {
        reading = reading + scale();
    }
};

// The destructor writes a member no caller through `Meter` can read.
struct Fine : Meter {
    unsigned held;

    verified explicit Fine(unsigned value)
        expects (value < 100u)
        ensures (reading == value + 2u && held == 0u)
        : Meter(value), held(0u)
    {}

    verified unsigned scale() const noexcept override
        ensures (result == 2u)
    {
        return 2u;
    }

    verified ~Fine() override
        expects (reading < 1000u)
        ensures (old(reading) < 1000u)
    {
        held = 1u;
    }
};

// The destructor C++ generates runs `Meter`'s and nothing else.
struct Coarse final : Meter {
    unsigned extra = 1u;

    verified explicit Coarse(unsigned value)
        expects (value < 100u)
        ensures (reading == value + 2u && extra == 1u)
        : Meter(value)
    {}
};

verified unsigned measured(unsigned value)
    expects (value < 100u)
    ensures (result == value + value + 4u)
{
    Fine fine(value);
    Coarse coarse(value);
    return fine.reading + coarse.reading;
}

struct Gauge {
    unsigned level;

    verified explicit Gauge(unsigned start)
        ensures (level == start)
        : level(start)
    {}

    virtual ~Gauge() = default;

    virtual verified void raise()
        expects (level < 100u)
        ensures (level > old(level) && level <= old(level) + 2u)
    {
        level = level + 1u;
    }
};

struct Counted final : Gauge {
    verified explicit Counted(unsigned start)
        ensures (level == start)
        : Gauge(start)
    {}

    verified void raise() override
        expects (level < 100u)
        ensures (level == old(level) + 2u)
    {
        level = level + 2u;
    }
};

verified unsigned raised(Gauge& gauge)
    expects (gauge.level < 100u)
    ensures (result == gauge.level && result > old(gauge.level))
{
    gauge.raise();
    return gauge.level;
}

} // namespace

int main() {
    const Frame frame{Square(1u, 2u), 3u};
    const Dial dial(4u);
    Gauge gauge(9u);
    Counted counted(9u);
    const unsigned first = raised(gauge);
    const unsigned second = raised(counted);
    std::printf("%u %u %u %u\n", known(5u, 7u), through_member(frame), dial.at, measured(3u));
    std::printf("%u %u\n", first, second);
    return 0;
}
