// Refused twin of fixtures/equivalence/virtual_functions.cpp (tests/negative/refused_twins.sh):
// the same program, except that Exact::reading requires more than
// Meter::reading, which it overrides.
// Verified virtual functions erase to the virtual functions as written (SPEC.md
// ERASE-004, ABI-001, CLASS-013, CLASS-016). The contracts leave and nothing
// takes their place: each class keeps its virtual table, each override its
// slot, `override`, `final` and the pure-specifier stay, and a call through a
// base stays a call through the virtual table. `virtual_functions.reference.cpp`
// is this program erased by hand.
#include <cstdio>

namespace {

struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

struct Triangle final : Shape {
    verified unsigned sides() const override
        ensures (result == 3u)
    {
        return 3u;
    }
};

struct Square : Shape {
    verified unsigned sides() const
        ensures (result == 4u)
    {
        return 4u;
    }
};

verified unsigned through_reference(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

} // namespace

// External linkage: the virtual table and every function keep their symbols.
struct Meter {
    virtual ~Meter() = default;

    virtual verified unsigned reading(unsigned value) const
        expects (value < 1000u)
        ensures (result >= value)
    {
        return value;
    }
};

struct Exact final : Meter {
    verified unsigned reading(unsigned value) const override
        expects (value < 10u)
        ensures (result == value)
    {
        return value + 0u;
    }
};

verified unsigned through_pointer(const Exact* meter, unsigned value)
    expects (readable(meter) && value < 100u)
    ensures (result == value)
{
    return meter->reading(value);
}

verified unsigned qualified(const Meter& meter, unsigned value)
    expects (value < 10u)
    ensures (result >= value)
{
    return meter.Meter::reading(value);
}

int main(int argc, char**) {
    const Triangle triangle;
    const Square square;
    const Meter meter;
    const Exact exact;
    const Shape& chosen = argc > 1 ? static_cast<const Shape&>(triangle) : square;
    const Meter& measured = argc > 1 ? meter : static_cast<const Meter&>(exact);
    std::printf("%u %u %u\n", through_reference(triangle), through_reference(square), through_reference(chosen));
    std::printf("%u %u %u\n", through_pointer(&exact, 6u), qualified(measured, 4u), measured.reading(8u));
    return 0;
}
