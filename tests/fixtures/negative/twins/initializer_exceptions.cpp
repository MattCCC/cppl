// SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001
// The initializer of `kept` may throw while the lock constructed before it
// holds 1: its destructor then runs where its precondition is false, whatever
// the body would have done afterwards.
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

struct MemberFirst {
    Lock lock;
    unsigned kept;

    verified explicit MemberFirst(unsigned value)
        ensures (lock.held == 0u && kept == value)
        : lock{1u}, kept(checked(value))
    {
        lock.held = 0u;
    }
};

int main() {
    const MemberFirst made(3u);
    return made.kept == 3u ? 0 : 1;
}
