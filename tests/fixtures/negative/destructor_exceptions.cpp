// SPEC: CLASS-005, EXCEPT-001
// An exception that leaves a local's scope runs its destructor as it goes, at
// the values its object holds there (Annex K.2): a throw while the local holds
// what its destructor refuses is refused, and so is a call then to a function
// not shown not to end by an exception. A call of a function that is not
// verified is refused whatever it throws.
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {
    }
};

verified unsigned thrown(unsigned value)
    ensures (result == 0u)
{
    Lock lock{1u};
    if (value != 0u) {
        throw 1;
    }
    lock.held = 0u;
    return 0u;
}

unsigned plain(unsigned value) {
    return value;
}

verified unsigned throwing(unsigned value)
    ensures (result == value)
{
    if (value > 8u) {
        throw 2;
    }
    return value;
}

verified unsigned unverified_call(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    return plain(value);
}

verified unsigned throwing_call(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    const unsigned copied = throwing(value);
    lock.held = 0u;
    return copied;
}

int main() {
    return static_cast<int>(thrown(0u) + unverified_call(0u) + throwing_call(0u));
}
