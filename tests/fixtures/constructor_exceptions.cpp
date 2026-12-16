// SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001, EXCEPTCONCUR-001
// A constructor an exception may leave. Its postcondition describes the object
// only where it returns normally; where its body throws, C++ destroys the
// members and bases already constructed, the last one first, and, after a
// target it delegated to has returned, the whole object. Each such destructor
// is owed its precondition at what its object holds there.
#include <cstdio>
#include <stdexcept>

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned checked(unsigned value)
    ensures (result == value && result <= 10u)
{
    if (value > 10u) {
        throw std::invalid_argument("large");
    }
    return value;
}

struct Meter {
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (reading == value && value <= 10u)
        : reading(value)
    {
        if (value > 10u) {
            throw std::invalid_argument("large");
        }
    }
};

struct Counted {
    unsigned count;

    verified explicit Counted(unsigned value)
        ensures (count == value && value <= 10u)
        : count(checked(value))
    {}
};

struct Guarded {
    Lock lock;
    unsigned kept;

    verified explicit Guarded(unsigned value)
        ensures (lock.held == 0u && kept == value && value != 3u)
        : lock{0u}, kept(value)
    {
        if (value == 3u) {
            throw 5;
        }
        const unsigned seen = checked(value % 10u);
        lock.held = seen;
        lock.held = 0u;
    }
};

struct Ordered {
    unsigned first;
    Lock lock;

    verified explicit Ordered(unsigned value)
        ensures (first <= 10u && lock.held == 0u)
        : first(checked(value)), lock{0u}
    {}
};

struct Owner {
    unsigned held;

    verified Owner()
        ensures (held == 0u)
        : held(0u)
    {}

    verified explicit Owner(unsigned value)
        ensures (held == 0u && value != 7u)
        : Owner()
    {
        if (value == 7u) {
            throw 7;
        }
    }

    verified ~Owner()
        expects (held == 0u)
    {}
};

struct Settled {
    unsigned kept;

    verified explicit Settled(unsigned value)
        ensures (kept <= 10u)
        : kept(0u)
    {
        try {
            kept = checked(value);
        } catch (...) {
            kept = 1u;
        }
    }
};

verified unsigned metered(unsigned value)
    ensures (result <= 10u)
{
    try {
        Meter meter(value);
        return meter.reading;
    } catch (...) {
        return 0u;
    }
}

verified unsigned kept_by(unsigned value)
    ensures (result == value || result == 11u)
{
    try {
        Guarded guarded(value);
        return guarded.kept;
    } catch (...) {
        return 11u;
    }
}

verified unsigned settled(unsigned value)
    ensures (result <= 10u)
{
    Settled held(value);
    return held.kept;
}

int main() {
    std::printf("%u %u %u %u\n", metered(4u), metered(40u), kept_by(2u), kept_by(3u));
    std::printf("%u %u\n", settled(9u), settled(90u));
    unsigned thrown = 0u;
    try {
        const Counted counted(50u);
        thrown += counted.count;
    } catch (const std::invalid_argument&) {
        thrown += 1u;
    }
    try {
        const Owner owner(7u);
        thrown += owner.held;
    } catch (int code) {
        thrown += static_cast<unsigned>(code);
    }
    try {
        const Ordered ordered(6u);
        thrown += ordered.first;
    } catch (...) {
        thrown += 100u;
    }
    std::printf("%u\n", thrown);
    return 0;
}
