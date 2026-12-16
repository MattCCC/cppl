// SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-009, CLASS-020
// What the handlers of a function-try-block do is part of the function: what
// one returns and what it leaves in a referent are owed to the contract, and
// the function's own by-value object ends after them.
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

verified unsigned swallowed(unsigned value)
    ensures (result == value)
try {
    return throwing(value);
} catch (...) {
    return 0u;
}

verified void unsettled(unsigned value, unsigned& total)
    ensures (total == value)
try {
    total = throwing(value);
} catch (...) {
    total = 0u;
}

verified unsigned unreleased(Lock lock, unsigned value)
    ensures (result <= 8u)
try {
    lock.held = 1u;
    const unsigned got = throwing(value);
    lock.held = 0u;
    return got;
} catch (...) {
    return 0u;
}

int main() {
    unsigned total = 0u;
    unsettled(9u, total);
    return static_cast<int>(swallowed(0u) + unreleased({0u}, 0u) + total);
}
