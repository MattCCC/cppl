// SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001, EXCEPTCONCUR-001
// An exception may leave a constructor from a mem-initializer, or from a
// constructor C++ calls on a base, a member or an element. C++ then destroys
// what was constructed before it, the last one first, and nothing else: each
// such destructor is owed its precondition at what its object holds there, and
// the subobject whose initializer threw is not destroyed.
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
        ensures (lock.held == 0u && kept == value && value <= 10u)
        : lock{0u}, kept(checked(value))
    {}
};

struct BaseFirst : Lock {
    unsigned kept;

    verified explicit BaseFirst(unsigned value)
        ensures (held == 0u && kept == value && value <= 10u)
        : Lock{0u}, kept(checked(value))
    {}
};

struct Slot {
    unsigned held;

    verified explicit Slot(unsigned from = 0u)
        ensures (held == 0u && from <= 10u)
        : held(0u)
    {
        if (from > 10u) {
            throw 3;
        }
    }

    verified ~Slot()
        expects (held == 0u)
    {}
};

struct Slots {
    Slot slots[2];
    Slot last;

    verified explicit Slots(unsigned value)
        ensures (slots[1].held == 0u && last.held == 0u && value <= 10u)
        : last(value)
    {}
};

verified unsigned by_member(unsigned value)
    ensures (result <= 11u)
{
    try {
        MemberFirst made(value);
        return made.kept;
    } catch (...) {
        return 11u;
    }
}

verified unsigned by_base(unsigned value)
    ensures (result <= 11u)
{
    try {
        BaseFirst made(value);
        return made.kept;
    } catch (...) {
        return 11u;
    }
}

int main() {
    unsigned caught = 0u;
    try {
        const Slots slots(11u);
        caught += 10u + slots.last.held;
    } catch (int code) {
        caught += static_cast<unsigned>(code);
    }
    const bool agree = by_member(4u) == 4u && by_member(40u) == 11u && by_base(10u) == 10u && by_base(11u) == 11u;
    return agree && caught == 3u ? 0 : 1;
}
