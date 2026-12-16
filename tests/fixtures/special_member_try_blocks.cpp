// SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-009
// The body of a constructor or a destructor may be a function-try-block. Its
// handlers also catch what a mem-initializer throws, and run once the bases and
// members of the object are destroyed, the parameters still alive. A handler
// that runs to its end throws the exception again, so no handler completes an
// object; one of a destructor may return, and nothing is destroyed twice.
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
        throw 1;
    }
    return value;
}

struct Meter {
    Lock lock;
    unsigned reading;

    verified explicit Meter(unsigned value)
        ensures (lock.held == 0u && reading == value && value <= 10u)
    try : lock{0u}, reading(checked(value)) {
    } catch (int) {
        throw value;
    }
};

struct Gauge {
    Lock lock;
    unsigned level;

    verified explicit Gauge(unsigned value)
        ensures (lock.held == 0u && level == value && value <= 10u)
    try : lock{1u}, level(0u) {
        lock.held = 0u;
        level = checked(value);
    } catch (...) {
    }
};

struct Session {
    Lock lock;
    unsigned used;

    verified ~Session()
        expects (lock.held <= 1u)
    try {
        lock.held = 0u;
        used = checked(used);
    } catch (...) {
        return;
    }
};

verified unsigned opened(unsigned value)
    ensures (result <= 11u)
{
    try {
        const Meter meter(value);
        return meter.reading;
    } catch (...) {
        return 11u;
    }
}

int main() {
    unsigned thrown = 0u;
    try {
        const Meter meter(40u);
        thrown = meter.reading + 1u;
    } catch (unsigned value) {
        thrown = value;
    }
    unsigned again = 0u;
    try {
        const Gauge gauge(12u);
        again = gauge.level + 1u;
    } catch (int code) {
        again = static_cast<unsigned>(code);
    }
    bool closed = false;
    {
        const Session session{{1u}, 40u};
        closed = session.used == 40u;
    }
    return thrown == 40u && again == 1u && closed && opened(4u) == 4u && opened(40u) == 11u ? 0 : 1;
}
