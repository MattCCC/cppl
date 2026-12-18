// SPEC: EXPR-029, LOOP-005, COVERAGE-071, COVERAGE-072
verified unsigned reset(unsigned x)
    ensures (result == x + 1u)
{
    auto next = [x]() mutable { return ++x; };
    next();
    auto other = next;
    return other();
}

verified unsigned shared_state(unsigned x)
    ensures (result == x + 2u)
{
    auto next = [v = x]() mutable { return ++v; };
    auto other = next;
    next();
    return other();
}

verified unsigned lost_reference(unsigned& x)
    ensures (x == old(x))
{
    auto step = [&x]() {
        ++x;
        return x;
    };
    auto other = step;
    return other();
}

verified unsigned carried(unsigned n)
    ensures (result == 0u)
{
    auto update = [x = 0u](bool write) mutable {
        if (write) {
            x = 1u;
        }
        return x;
    };
    auto copy = update;
    while (n > 0u)
        invariant (true)
        decreases (n)
    {
        copy(true);
        --n;
    }
    return copy(false);
}

verified unsigned conflicting(unsigned x)
    ensures (result == 1u)
{
    auto step = [n = x]() mutable { return ++n; };
    auto copy = step;
    return copy() - copy();
}

verified unsigned escapes(unsigned x)
    ensures (result == x)
{
    auto read = [x]() { return x; };
    auto other = read;
    unsigned value = 0u;
    unsafe {
        value = other();
    }
    return value;
}

struct Box {
    unsigned value;
};

verified unsigned copy_record(unsigned x)
    ensures (result == x)
{
    Box b{x};
    auto read = [b]() { return b.value; };
    auto other = read;
    return other();
}
