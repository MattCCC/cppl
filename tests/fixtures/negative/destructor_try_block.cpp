// SPEC: CLASS-005, CLASS-015, EXCEPT-001, DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002
// The handlers of a destructor's function-try-block run after the members of
// its object are destroyed, so one that names a member is undefined, and throw
// the exception again where they end unless they return: a destructor is
// declared not to throw, and the first handler that ends lets one reach its end.
// A handler that returns does not excuse what the exception destroyed first.
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

struct Meter {
    unsigned reading;

    verified ~Meter()
        expects (reading == 0u)
    try {
    } catch (...) {
        this->reading = 0u;
    }
};

struct Loud {
    unsigned reading;

    verified ~Loud()
        ensures (true)
    try {
        if (reading > 10u) {
            throw 1;
        }
    } catch (int) {
    } catch (...) {
        return;
    }
};

struct Locked {
    Lock lock;

    verified ~Locked()
        ensures (true)
    try {
        if (lock.held > 10u) {
            throw 1;
        }
        lock.held = 0u;
    } catch (...) {
        return;
    }
};

int main() {
    const Meter meter{0u};
    const Loud loud{0u};
    const Locked locked{{0u}};
    return static_cast<int>(meter.reading + loud.reading + locked.lock.held);
}
