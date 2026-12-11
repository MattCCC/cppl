// SPEC: CONTRACT-012, CLASS-005, STMT-008
// Locals of classes with destructors initialized from braced functional casts
// and declared by labelled statements, attacked where a destructor's
// precondition fails (SPEC.md CONTRACT-012, CLASS-005, STMT-008).
// `Lock{1u}` initializes the local by `=`, parentheses and direct
// initialization, `Lock{v}` through `auto` with `v` unknown; an empty list
// leaves a default member initializer of 1; a member list and an array member
// hold a 1; a conditional member is 1 where `v > 3`; a loop body's lock is
// destroyed at `break` holding its counter; and labelled locks are destroyed
// holding 1 at an inner return, under two labels, at the end of a nested
// block, at a `break` and from a cast. Each destructor runs where its
// precondition is not established, and each is refused at the point it runs.
// The true counterparts are in `destructor_casts_adversarial.cpp`.

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

struct Pinned {
    unsigned held = 1u;
    unsigned spare;

    verified ~Pinned()
        expects (held == 0u)
    {}
};

struct Pair {
    unsigned a;
    unsigned b;

    verified ~Pair()
        expects (a == 0u && b == 0u)
    {}
};

struct Multi {
    unsigned held[2];

    verified ~Multi()
        expects (held[0] == 0u && held[1] == 0u)
    {}
};

verified unsigned held_one(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{1u};
    return v;
}

verified unsigned auto_temp(unsigned v)
    ensures (result == v)
{
    auto lock = Lock{v};
    return v;
}

verified unsigned parens(unsigned v)
    ensures (result == v)
{
    Lock lock = (Lock{1u});
    return v;
}

verified unsigned direct_paren(unsigned v)
    ensures (result == v)
{
    Lock lock(Lock{1u});
    return v;
}

verified unsigned defaulted(unsigned v)
    ensures (result == v)
{
    Pinned pin = Pinned{};
    return v;
}

verified unsigned second(unsigned v)
    ensures (result == v)
{
    Pair pair = Pair{0u, 1u};
    return v;
}

verified unsigned multi(unsigned v)
    ensures (result == v)
{
    Multi m = Multi{{0u, 1u}};
    return v;
}

verified unsigned chosen(unsigned v)
    ensures (result == v)
{
    Lock lock = Lock{v > 3u ? 1u : 0u};
    return v;
}

verified unsigned broken(unsigned n)
    expects (n < 10u)
    ensures (result <= n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
        Lock lock = Lock{i};
        if (i == 2u) {
            break;
        }
        lock.held = 0u;
    }
    return i;
}

verified unsigned held_at_return(unsigned x)
    ensures (result == x)
{
ready:
    Lock lock{0u};
    lock.held = 1u;
    if (x > 0u) {
        return x;
    }
    lock.held = 0u;
    return x;
}

verified unsigned stacked(unsigned x)
    ensures (result == x)
{
first:
second:
    Lock lock{1u};
    return x;
}

verified unsigned nested(unsigned x)
    ensures (result == x)
{
    {
ready:
        Lock lock{1u};
    }
    return x;
}

verified unsigned looped(unsigned n)
    expects (n < 10u)
    ensures (result <= n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
ready:
        Lock lock{1u};
        if (i == 2u) {
            break;
        }
        lock.held = 0u;
    }
    return i;
}

verified unsigned cast_labelled(unsigned x)
    ensures (result == x)
{
ready:
    Lock lock = Lock{1u};
    return x;
}
