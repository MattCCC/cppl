// SPEC: EXPR-029, CONSTRUCT-078, DEFINEDBEHAVIOR-010
verified unsigned repeated()
    ensures (result == 2u)
{
    unsigned n = 0u;
    auto read = [saved = ++n]() { return saved; };
    read();
    read();
    return n;
}

verified unsigned wrong_snapshot(unsigned n)
    ensures (result == n + 1u)
{
    auto read = [saved = n++]() { return saved; };
    return read();
}

verified int overflow(int n)
    ensures (result == result)
{
    auto read = [saved = ++n]() { return saved; };
    return read();
}

verified unsigned no_value()
    ensures (result == result)
{
    unsigned n;
    auto read = [saved = n--]() { return saved; };
    return read();
}

verified unsigned unordered(unsigned n)
    ensures (result == 1u)
{
    auto read = [before = n, after = ++n]() { return after - before; };
    return read();
}

verified unsigned lost_update(unsigned n)
    ensures (result == 0u)
{
    unsigned x = 0u;
    while (n > 0u)
        invariant (true)
        decreases (n)
    {
        auto read = [saved = ++x]() { return saved; };
        --n;
    }
    return x;
}
