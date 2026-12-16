// SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-009
// The body of a verified function may be a function-try-block (C++
// [dcl.fct.def.general]): its handlers see the parameters, which outlive them,
// and the function returns where one ends without leaving it otherwise.
#include <cstdio>

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned throwing(unsigned value)
    ensures (result == value && result <= 8u)
{
    if (value > 8u) {
        throw 2;
    }
    return value;
}

verified unsigned bounded(unsigned value)
    ensures (result <= 8u)
try {
    return throwing(value);
} catch (int) {
    return 8u;
}

verified void settled(unsigned value, unsigned& total) noexcept
    ensures (total == 0u || total == value)
try {
    total = value;
    total = throwing(value);
} catch (...) {
    total = 0u;
}

verified auto selected(unsigned value) -> unsigned
    ensures (result == value || result == 7u)
try {
    if (value > 8u) {
        throw value;
    }
    return value;
} catch (unsigned thrown) {
    if (thrown == value) {
        return 7u;
    }
    throw;
}

template <typename T>
verified T echoed(T value)
    ensures (result == value)
try {
    if (value > 8u) {
        throw value;
    }
    return value;
} catch (T thrown) {
    return thrown;
}

struct Meter {
    unsigned reading;

    verified unsigned read() const
        ensures (result == reading || result == 0u)
    try {
        return throwing(reading);
    } catch (...) {
        return 0u;
    }

    verified static unsigned clamp(unsigned value)
        ensures (result <= 8u)
    try {
        return throwing(value);
    } catch (int) {
        return 8u;
    } catch (...) {
        return 0u;
    }
};

verified unsigned released(Lock lock, unsigned value)
    ensures (result <= 8u)
try {
    lock.held = 1u;
    const unsigned got = throwing(value);
    lock.held = 0u;
    return got;
} catch (...) {
    lock.held = 0u;
    return 0u;
}

int main() {
    unsigned low = 3u, high = 3u;
    settled(5u, low);
    settled(9u, high);
    std::printf("%u %u\n", bounded(3u), bounded(9u));
    std::printf("%u %u\n", low, high);
    std::printf("%u %u\n", selected(4u), selected(9u));
    std::printf("%u %u\n", echoed(5u), echoed(9u));
    std::printf("%u %u %u\n", Meter{6u}.read(), Meter{9u}.read(), Meter::clamp(10u));
    std::printf("%u %u\n", released({0u}, 4u), released({0u}, 9u));
    return 0;
}
