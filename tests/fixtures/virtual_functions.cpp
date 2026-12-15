// SPEC: CONTRACT-014, CLASS-006, CLASS-016, CLASS-017, CONTRACTCOMP-009, INTERACT-005
// SPEC: BOUNDARYEX-007, CORPUS-031, CONSTRUCT-059, CONSTRUCT-146, CONSTRUCT-147
// Virtual functions verified against their own contracts, each override
// checked substitutable for what it overrides, and calls through a base
// verified from the base's contract: through a reference, through a pointer
// under its capability, on the object a member function runs on, down an
// abstract interface, an abstract override of it and an override written
// without saying so. A call that names its target, by qualification or
// through a final class or function, is the statically bound call it is. A
// virtual function may write its object, a mutable member included, and state a
// measure: its overrides write no more and state a measure no larger (SPEC.md
// CLASS-021).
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
        ensures (result == 4u)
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

// A virtual function that writes its object, and an override that writes less.
struct Counter {
    unsigned count = 0u;

    virtual verified void bump()
        expects (count < 100u)
        ensures (count >= old(count) && count <= old(count) + 1u)
    {
        count = count + 1u;
    }
};

struct Stalled final : Counter {
    verified void bump() override
        expects (count < 100u)
        ensures (count == old(count))
    {}
};

// Whichever runs, the count is at most one more.
verified unsigned bumped(Counter& counter)
    expects (counter.count < 100u)
    ensures (result <= old(counter.count) + 1u && result == counter.count)
{
    counter.bump();
    return counter.count;
}

// A virtual function that writes nothing, and an override that writes a member
// the overridden function may write (SPEC.md CLASS-009, CLASS-021).
struct Level {
    unsigned height = 7u;

    virtual verified void settle()
        expects (height <= 10u)
        ensures (height <= 10u)
    {}
};

struct Sinking final : Level {
    verified void settle() override
        ensures (height == 0u)
    {
        height = 0u;
    }
};

// A caller knows of the member what the contract it called states.
verified unsigned level_after(Level& level)
    expects (level.height <= 10u)
    ensures (result <= 10u && result == level.height)
{
    level.settle();
    return level.height;
}

// A const virtual function writing a mutable member.
struct Cached {
    mutable unsigned calls = 0u;

    virtual verified unsigned value() const
        ensures (result == 6u && calls == 1u)
    {
        calls = 1u;
        return 6u;
    }
};

struct Direct final : Cached {
    verified unsigned value() const override
        ensures (result == 6u && calls == 1u)
    {
        calls = 1u;
        return 6u;
    }
};

verified unsigned cached_value(const Cached& cached)
    ensures (result == 6u)
{
    return cached.value();
}

// A measure on a virtual function, and an override that recurses at one no
// larger than its base's.
struct Measured {
    virtual ~Measured() = default;

    virtual verified unsigned down(unsigned n) const
        ensures (result == 0u)
        decreases (n)
    {
        return 0u;
    }
};

struct Stepping final : Measured {
    verified unsigned down(unsigned n) const override
        ensures (result == 0u)
        decreases (n)
    {
        return n == 0u ? 0u : down(n - 1u);
    }
};

verified unsigned counted_down(const Measured& measured, unsigned n)
    ensures (result == 0u)
    decreases (n)
{
    return measured.down(n);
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
    Counter counter;
    Stalled stalled;
    const Direct direct;
    const Stepping stepping;
    std::printf("%u %u %u %u\n", bumped(counter), bumped(stalled), cached_value(direct), counted_down(stepping, 5u));
    Level level;
    Sinking sinking;
    std::printf("%u %u\n", level_after(level), level_after(sinking));
    return 0;
}
