// Refused twin of fixtures/virtual_functions.cpp (tests/negative/refused_twins.sh): the same
// program, except that Cube::sides, an override that does not say it is one,
// guarantees less than Square::sides, which it overrides.
// SPEC: CONTRACT-014, CLASS-006, CLASS-016, CLASS-017, CONTRACTCOMP-009, INTERACT-005
// SPEC: BOUNDARYEX-007, CORPUS-031, CONSTRUCT-059, CONSTRUCT-146, CONSTRUCT-147
// Virtual functions verified against their own contracts, each override
// checked substitutable for what it overrides, and calls through a base
// verified from the base's contract: through a reference, through a pointer
// under its capability, on the object a member function runs on, down an
// abstract interface, an abstract override of it and an override written
// without saying so. A call that names its target, by qualification or
// through a final class or function, is the statically bound call it is.
#include <cstdio>

namespace {

// An interface: a contract and no body.
struct Shape {
    virtual ~Shape() = default;

    virtual verified unsigned sides() const
        ensures (result >= 3u) = 0;
};

// An override's object may have members of its own.
struct Triangle final : Shape {
    unsigned base = 5u;

    verified unsigned sides() const override
        ensures (result == 3u)
    {
        return 3u;
    }

    verified unsigned width() const
        ensures (result == base)
    {
        return base;
    }
};

// An abstract override, checked against what it overrides like any other.
struct Polygon : Shape {
    verified unsigned sides() const override
        ensures (result >= 4u) = 0;

    // A call on the object a member function runs on dispatches too.
    verified unsigned corners() const
        ensures (result >= 4u)
    {
        return sides();
    }
};

struct Square : Polygon {
    verified unsigned sides() const override
        ensures (result == 4u)
    {
        return 4u;
    }
};

// An override that does not say it is one is one.
struct Cube final : Square {
    verified unsigned sides() const
        ensures (result >= 3u)
    {
        return 4u;
    }
};

// A virtual function with a body, and an override weakening its
// precondition and strengthening its postcondition (SPEC.md O.8).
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
        ensures (result == value)
    {
        return value;
    }
};

verified unsigned through_reference(const Shape& shape)
    ensures (result >= 3u)
{
    return shape.sides();
}

verified unsigned through_pointer(const Meter* meter, unsigned value)
    expects (readable(meter) && value < 100u)
    ensures (result >= value)
{
    return meter->reading(value);
}

verified unsigned through_polygon(const Polygon& polygon)
    ensures (result >= 4u)
{
    return polygon.corners();
}

// Qualified, the call runs the function it names.
verified unsigned qualified(const Meter& meter, unsigned value)
    expects (value < 10u)
    ensures (result >= value)
{
    return meter.Meter::reading(value);
}

// Through a final class, no other function can run.
verified unsigned through_final(const Cube& cube)
    ensures (result == 4u)
{
    return cube.sides();
}

} // namespace

// A class of external linkage may be overridden by another unit, unless it,
// or the function a call names, is final.
struct Sealed final {
    virtual ~Sealed() = default;

    virtual verified unsigned code() const
        ensures (result == 7u)
    {
        return 7u;
    }
};

struct Settled {
    virtual ~Settled() = default;

    virtual verified unsigned code() const final
        ensures (result == 9u)
    {
        return 9u;
    }
};

verified unsigned sealed_code(const Sealed& sealed)
    ensures (result == 7u)
{
    return sealed.code();
}

verified unsigned settled_code(const Settled& settled)
    ensures (result == 9u)
{
    return settled.code();
}

int main() {
    const Triangle triangle;
    const Square square;
    const Cube cube;
    const Meter meter;
    const Exact exact;
    const Sealed sealed;
    const Settled settled;
    std::printf("%u %u %u\n", through_reference(triangle), through_reference(square), through_reference(cube));
    std::printf("%u %u\n", through_pointer(&meter, 5u), through_pointer(&exact, 6u));
    std::printf("%u %u\n", through_polygon(square), through_polygon(cube));
    std::printf("%u %u %u\n", qualified(exact, 4u), through_final(cube), triangle.width());
    std::printf("%u %u\n", sealed_code(sealed), settled_code(settled));
    return 0;
}
