// SPEC: DEFINEDBEHAVIOR-010
// An object is read only after every path to the read has given it a value.

verified unsigned false_uninitialized_local()
    ensures (true)
{
    unsigned x;
    return x;
}

verified unsigned false_initialized_on_one_path(bool b)
    ensures (true)
{
    unsigned x;
    if (b) {
        x = 1u;
    }
    return x;
}

verified unsigned true_initialized_on_every_path(bool b)
    ensures (result <= 2u)
{
    unsigned x;
    if (b) {
        x = 1u;
    } else {
        x = 2u;
    }
    return x;
}

verified unsigned false_initialized_in_a_loop(unsigned n)
    ensures (true)
{
    unsigned x;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        x = i;
    }
    return x;
}

verified unsigned true_unused_uninitialized_local(unsigned y)
    ensures (result == y)
{
    unsigned x;
    (void)&x;
    return y;
}

verified unsigned false_uninitialized_element()
    ensures (true)
{
    unsigned a[2];
    a[0] = 1u;
    return a[1];
}

struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned false_uninitialized_member()
    ensures (true)
{
    Pair p;
    p.first = 1u;
    return p.second;
}

verified unsigned true_missing_members_are_zero()
    ensures (result == 0u)
{
    const Pair p{.first = 7u};
    return p.second;
}

verified unsigned true_value_initialized()
    ensures (result == 0u)
{
    const Pair p{};
    const unsigned x{};
    return p.first + p.second + x;
}

verified unsigned false_reads_itself()
    ensures (true)
{
    unsigned x = x + 1u;
    return x;
}
