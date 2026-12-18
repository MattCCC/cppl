// SPEC: EXPR-029, EXPR-002, LOOP-005, COVERAGE-071, COVERAGE-072
verified unsigned forgotten(unsigned x)
    ensures (result == x + 1u)
{
    auto step = [x]() mutable { return ++x; };
    step();
    return step();
}

verified unsigned stale_init(unsigned x)
    ensures (result == x)
{
    auto add = [n = x](auto v) mutable {
        n += v;
        return n;
    };
    add(1u);
    return add(0);
}

verified unsigned original(unsigned& x)
    ensures (x == old(x) + 1u)
{
    auto step = [x]() mutable {
        ++x;
        return x;
    };
    return step();
}

verified unsigned unordered_calls(unsigned x)
    ensures (result == 1u)
{
    auto step = [n = x]() mutable { return ++n; };
    return step() - step();
}

verified unsigned loop_copy(unsigned n)
    ensures (result == 0u)
{
    unsigned x = 0u;
    auto update = [x](bool change) mutable {
        if (change) {
            x = 1u;
        }
        return x;
    };
    while (n > 0u)
        invariant (true)
        decreases (n)
    {
        update(true);
        --n;
    }
    return update(false);
}

verified unsigned loop_init(unsigned n)
    ensures (result == 0u)
{
    auto update = [x = 0u](bool change) mutable {
        if (change) {
            x = 1u;
        }
        return x;
    };
    while (n > 0u)
        invariant (true)
        decreases (n)
    {
        update(true);
        --n;
    }
    return update(false);
}

verified int overflow(int x)
    expects (x < 2147483647)
    ensures (result > x)
{
    auto step = [x]() mutable { return ++x; };
    step();
    return step();
}
