// SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001, DEFINEDBEHAVIOR-026
// What an exception leaving a constructor may not hide: each destructor C++
// then runs owes its precondition, a normal return owes the postcondition,
// and one thrown where nothing models what it destroys is refused by name.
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

struct ThrownHeld {
    Lock lock;

    verified explicit ThrownHeld(unsigned value)
        ensures (lock.held == 0u)
        : lock{1u}
    {
        if (value == 3u) {
            throw 5;
        }
        lock.held = 0u;
    }
};

struct CalledHeld {
    Lock lock;
    unsigned kept;

    verified explicit CalledHeld(unsigned value)
        ensures (lock.held == 0u && kept == value)
        : lock{1u}, kept(value)
    {
        kept = checked(value);
        lock.held = 0u;
    }
};

struct Overclaimed {
    unsigned reading;

    verified explicit Overclaimed(unsigned value)
        ensures (reading < 10u)
        : reading(value)
    {
        if (value > 10u) {
            throw 2;
        }
    }
};

struct Owner {
    unsigned held;

    verified Owner()
        ensures (held == 0u)
        : held(0u)
    {}

    verified explicit Owner(unsigned value)
        ensures (held == 0u)
        : Owner()
    {
        held = 1u;
        if (value == 7u) {
            throw 7;
        }
        held = 0u;
    }

    verified ~Owner()
        expects (held == 0u)
    {}
};

struct MemberFirst {
    Lock lock;
    unsigned kept;

    verified explicit MemberFirst(unsigned value)
        ensures (kept == value)
        : lock{1u}, kept(checked(value))
    {}
};

struct BaseFirst : Lock {
    unsigned kept;

    verified explicit BaseFirst(unsigned value)
        ensures (kept == value)
        : Lock{1u}, kept(checked(value))
    {}
};

struct Conditioned {
    Lock lock;

    verified explicit Conditioned(unsigned value)
        ensures (true)
        : lock{1u}
    {
        if (checked(value) == 3u) {
            lock.held = 0u;
        }
    }
};

struct Quiet {
    unsigned kept;

    verified explicit Quiet(unsigned value) noexcept
        ensures (kept == value)
        : kept(checked(value))
    {}
};

struct Pair {
    Lock first;
    Lock second;
};

struct Parted {
    Pair pair;

    verified explicit Parted(unsigned value)
        ensures (true)
        : pair{{0u}, {checked(value)}}
    {}
};

int main() {
    return 0;
}
