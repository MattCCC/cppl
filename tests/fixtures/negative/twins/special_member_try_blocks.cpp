// SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001, EXCEPTCONCUR-007
// The handler of a constructor's function-try-block is entered only after the
// members already constructed are destroyed: the lock still holds 1 where the
// initializer of `reading` throws, so its destructor's precondition is false
// there, whatever the handler does.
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
        ensures (lock.held == 0u && reading == value)
    try : lock{1u}, reading(checked(value)) {
        lock.held = 0u;
    } catch (int) {
        throw value;
    }
};

int main() {
    const Meter meter(3u);
    return meter.reading == 3u ? 0 : 1;
}
