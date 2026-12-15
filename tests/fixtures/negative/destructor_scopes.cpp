// SPEC: CLASS-005, STMT-008
// A local's destructor is modeled where the block declaring it ends. A local an
// init-statement declares lives until its statement ends, one with static
// storage until the program ends, a temporary until its full-expression ends,
// and an explicit destructor call ends a lifetime the block ends again. None of
// those destructions is modeled. An element or a member is destroyed with the
// local holding it: `arrayed` and `held` each leave one its destructor may not
// be run on.
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {
    }
};

verified unsigned selected(unsigned value)
    ensures (result == 0u)
{
    if (Lock lock{0u}; value == 0u) {
        return 0u;
    }
    return 0u;
}

verified unsigned counted(unsigned count)
    ensures (result == count)
{
    unsigned total = 0u;
    for (Lock lock{0u}; total < count; total = total + 1u)
        invariant (total <= count)
    {
    }
    return total;
}

verified unsigned kept(unsigned value)
    ensures (result == value)
{
    static Lock lock{0u};
    return value;
}

verified unsigned temporary(unsigned value)
    ensures (result == 0u)
{
    return Lock{0u}.held;
}

verified unsigned ended_twice(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    lock.~Lock();
    return value;
}

struct Holder {
    Lock lock;
    unsigned count;
};

verified unsigned arrayed(unsigned value)
    ensures (result == value)
{
    Lock locks[2]{{0u}, {1u}};
    return value;
}

verified unsigned held(unsigned value)
    ensures (result == value)
{
    Holder holder{{1u}, value};
    return holder.count;
}

int main() {
    return static_cast<int>(selected(0u) + counted(0u) + kept(0u) + temporary(0u) + ended_twice(0u) + arrayed(0u) +
                            held(0u));
}
