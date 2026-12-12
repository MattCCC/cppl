// SPEC: EXCEPT-001, CLASS-005
// Exceptions an unsafe block may raise by another route, attacked (SPEC.md
// EXCEPT-001, CLASS-005; TRUST.md TCB-EXCEPT-003). A callee's unsafe block
// calls through a function pointer, calls a lambda that throws, rethrows from
// a handler, converts through an operator that throws and copies a member
// whose copy constructor throws; each caller calls it while a lock whose
// destructor requires `held == 0` holds 1, and is refused: the call may end
// by an exception, which runs that destructor while the lock holds 1. A function-try-block on a verified
// function is refused by name (`unsafe_routes_adv_try.cpp`). The accepted
// counterparts, each callee called with no such lock alive, are in
// `unsafe_routes_adversarial.cpp`.

struct Lock {
    unsigned held;
    unsigned spare;

    verified ~Lock()
        expects (held == 0u)
    {
        spare = 1u / (1u - held);
    }
};

void plain_thrower(unsigned x) {
    if (x == 1u) {
        throw 3;
    }
}

struct Converts {
    unsigned x;

    operator int() const {
        if (x == 1u) {
            throw 6;
        }
        return 0;
    }
};

struct Member {
    unsigned x;

    Member(unsigned v) : x(v) {}

    Member(const Member& other) : x(other.x) {
        if (other.x == 1u) {
            throw 8;
        }
    }
};

struct Holder {
    Member m;
};

verified void pointer_risky(unsigned x)
    ensures (true)
{
    unsafe {
        void (*f)(unsigned) = plain_thrower;
        f(x);
    }
}

verified void lambda_risky(unsigned x)
    ensures (true)
{
    unsafe {
        auto raise = [](unsigned y) {
            if (y == 1u) {
                throw 4;
            }
        };
        raise(x);
    }
}

verified void rethrow_risky(unsigned x)
    ensures (true)
{
    unsafe {
        try {
            if (x == 1u) {
                throw 1;
            }
        } catch (...) {
            throw;
        }
    }
}

verified void convert_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Converts c{x};
        const int i = c;
        (void)i;
    }
}

verified void copy_risky(unsigned x)
    ensures (true)
{
    unsafe {
        const Holder h{Member(x)};
        const Holder copy = h;
        (void)copy;
    }
}

verified unsigned pointer_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    pointer_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned lambda_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    lambda_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned rethrow_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    rethrow_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned convert_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    convert_risky(t);
    lock.held = 0u;
    return v;
}

verified unsigned copy_caller(unsigned v, unsigned t)
    ensures (result == v)
{
    Lock lock{1u, 0u};
    copy_risky(t);
    lock.held = 0u;
    return v;
}
