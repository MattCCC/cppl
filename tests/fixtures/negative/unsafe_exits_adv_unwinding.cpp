// An exception leaving an unsafe block, attacked (SPEC.md CLASS-004,
// CLASS-005, EXCEPT-001; TRUST.md TCB-OBJ-012, TCB-EXCEPT-003). The block's
// code is not lowered, so what may end it by an exception is read from it: a
// `throw` there while a local whose destructor runs is alive would run that
// destructor as the exception leaves, handed a member nothing establishes;
// a call to a function whose own block throws may end by an exception, as may
// a `new`, which would run the lock's destructor while it holds 1 (Annex K.2);
// and an exception leaving a constructor runs the destructor of a lock it
// constructed. The accepted counterparts are in `unsafe_exits_adversarial.cpp`.
struct Lock {
    unsigned held;
    unsigned spare;

    verified ~Lock()
        expects (held == 0u)
    {
        spare = 1u / (1u - held);
    }
};

verified void risky(unsigned x)
    ensures (true)
{
    unsafe {
        if (x == 1u) {
            throw 5;
        }
    }
}

verified unsigned direct(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        if (t == 1u) {
            throw 5;
        }
    }
    lock.held = 0u;
    return v;
}

verified unsigned nested(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        risky(t);
    }
    lock.held = 0u;
    return v;
}

verified unsigned called(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned allocated(unsigned v)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    unsafe {
        delete new unsigned(v);
    }
    lock.held = 0u;
    return v;
}

struct Made {
    Lock lock;
    unsigned a;

    verified Made(unsigned x)
        ensures (a == x) : lock{1u, 0u}, a(x)
    {
        risky(x);
        lock.held = 0u;
    }
};

struct Blocked {
    Lock lock;
    unsigned a;

    verified Blocked(unsigned x)
        ensures (a == x) : lock{0u, 0u}, a(x)
    {
        unsafe {
            risky(x);
        }
    }
};
