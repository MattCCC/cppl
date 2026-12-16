// SPEC: CLASS-005, EXCEPT-001
// The nearest refusals of `exceptional_unwinding.cpp`: each destructor runs as
// an exception leaves its local's scope, at the values its object holds where
// the exception was thrown, and what holds only where the statement completes
// -- a callee's postcondition, a write after the call -- is no fact there.
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

struct Count {
    unsigned left;

    verified ~Count()
        expects (left <= 5u)
    {}
};

verified unsigned throwing(unsigned value)
    ensures (result == value)
{
    if (value > 8u) {
        throw 2;
    }
    return value;
}

verified void release(unsigned& held, unsigned value)
    ensures (held == 0u)
{
    held = 0u;
    if (value > 8u) {
        throw 3;
    }
}

verified void spoil(unsigned& held, unsigned value)
    ensures (held == 0u)
{
    held = 1u;
    if (value > 8u) {
        throw 4;
    }
    held = 0u;
}

verified unsigned reset(unsigned& held, unsigned value)
    ensures (held == 0u && result == value)
{
    if (value > 8u) {
        throw 5;
    }
    held = 0u;
    return value;
}

verified unsigned held_across(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    const unsigned copied = throwing(value);
    lock.held = 0u;
    return copied;
}

verified unsigned thrown_while_held(unsigned value)
    ensures (result == 0u)
{
    Lock lock{1u};
    if (value != 0u) {
        throw 1;
    }
    lock.held = 0u;
    return 0u;
}

verified unsigned released_by_callee(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    release(lock.held, value);
    return value;
}

verified unsigned spoiled(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    spoil(lock.held, value);
    return value;
}

verified unsigned inner_held(unsigned value)
    ensures (result == value)
{
    Lock outer{0u};
    {
        Count inner{9u};
        const unsigned copied = throwing(value);
        inner.left = copied % 4u;
    }
    return value;
}

verified unsigned paired_held(unsigned value)
    ensures (result == value)
{
    Lock first{1u}, second{throwing(value) * 0u};
    first.held = 0u;
    return value;
}

verified unsigned returned_held(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    return reset(lock.held, value);
}

verified unsigned looped_held(unsigned value)
    ensures (result == value)
{
    Lock lock{0u};
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (i <= 3u && lock.held == 0u)
    {
        lock.held = 1u;
        lock.held = throwing(i) * 0u;
    }
    return value;
}

verified unsigned conditioned(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    if (throwing(value) > 2u) {
        lock.held = 0u;
        return value;
    }
    lock.held = 0u;
    return value;
}

int main() {
    return static_cast<int>(held_across(0u) + thrown_while_held(0u) + released_by_callee(0u) + spoiled(0u) +
                            inner_held(0u) + paired_held(0u) + returned_held(3u) + looped_held(0u) + conditioned(0u));
}
