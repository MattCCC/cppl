// SPEC: EXPR-029, CONSTRUCT-078
// Where a closure is called: at once, twice, in a loop, and with a branch in
// its body.

verified unsigned true_called_where_it_is_made(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    return [x] {
        return x + 1u;
    }();
}

verified unsigned false_called_where_it_is_made(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    return [x] {
        return x + 1u;
    }();
}

verified unsigned true_called_twice_writes_twice()
    ensures (result == 11u)
{
    unsigned total = 3u;
    auto add = [&total](unsigned by) {
        total += by;
    };
    add(4u);
    add(4u);
    return total;
}

verified unsigned false_called_twice_writes_once()
    ensures (result == 7u)
{
    unsigned total = 3u;
    auto add = [&total](unsigned by) {
        total += by;
    };
    add(4u);
    add(4u);
    return total;
}

verified unsigned true_called_in_a_loop(unsigned n)
    expects (n <= 10u)
    ensures (result == n)
{
    unsigned count = 0u;
    auto step = [&count] {
        count += 1u;
    };
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && count == i)
        decreases (n - i)
    {
        step();
        ++i;
    }
    return count;
}

verified unsigned false_called_in_a_loop_once(unsigned n)
    expects (n <= 10u)
    ensures (result == 1u)
{
    unsigned count = 0u;
    auto step = [&count] {
        count += 1u;
    };
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && count == i)
        decreases (n - i)
    {
        step();
        ++i;
    }
    return count;
}

verified unsigned true_branch_in_the_body(unsigned x)
    ensures (result <= 10u)
{
    auto clip = [](unsigned value) {
        return value > 10u ? 10u : value;
    };
    return clip(x);
}

verified unsigned false_branch_in_the_body(unsigned x)
    ensures (result < 10u)
{
    auto clip = [](unsigned value) {
        return value > 10u ? 10u : value;
    };
    return clip(x);
}

verified unsigned true_branch_keeps_a_small_value(unsigned x)
    expects (x <= 10u)
    ensures (result == x)
{
    auto clip = [](unsigned value) {
        return value > 10u ? 10u : value;
    };
    return clip(x);
}
