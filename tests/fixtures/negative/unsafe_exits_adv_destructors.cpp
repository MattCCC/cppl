// A destructor run at an exit of an unsafe block, attacked (SPEC.md CLASS-005,
// UNSAFE-005; TRUST.md TCB-OBJ-012). The block names the lock, so on each exit
// -- a `return`, a `break`, a `continue`, a `goto` -- the destructor is handed
// a member nothing establishes, and its precondition must be refused there,
// though every path through the block's end resets the lock first. `sample`
// is declared not to throw, so no call here is refused for an exception. The
// accepted counterparts, whose blocks never name the lock, are in
// `unsafe_exits_adversarial.cpp`.
unsigned samples = 0u;

unsafe unsigned sample() noexcept {
    ++samples;
    return samples % 2u;
}

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned returned(unsigned x)
    ensures (true)
{
    Lock lock{0u};
    unsafe {
        lock.held = 1u;
        if (sample() == 1u) {
            return 0u;
        }
    }
    lock.held = 0u;
    return 1u;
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
        Lock lock{0u};
        unsafe {
            lock.held = 1u;
            if (sample() == 1u) {
                break;
            }
        }
        lock.held = 0u;
    }
    return i;
}

verified unsigned continued(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
        Lock lock{0u};
        unsafe {
            lock.held = 1u;
            if (sample() == 1u) {
                continue;
            }
        }
        lock.held = 0u;
    }
    return i;
}

verified unsigned jumped(unsigned x)
    ensures (result == 1u)
{
    unsigned r = 1u;
    {
        Lock lock{0u};
        unsafe {
            lock.held = 1u;
            if (sample() == 1u) {
                goto done;
            }
        }
        lock.held = 0u;
    }
done:
    return r;
}
