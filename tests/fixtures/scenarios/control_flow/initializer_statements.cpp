// A statement that declares before it tests - `if (init; condition)`,
// `switch (init; condition)` - and the comma operator, whose left side runs
// first and whose value is its right side.

verified unsigned true_if_reads_its_initializer(unsigned x)
    expects (x < 100u)
    ensures (result == (x > 5u ? x + 1u : 0u))
{
    if (unsigned y = x + 1u; y > 6u) {
        return y;
    }
    return 0u;
}

verified unsigned false_if_tests_the_parameter(unsigned x)
    expects (x < 100u)
    ensures (result == (x > 6u ? x + 1u : 0u))
{
    if (unsigned y = x + 1u; y > 6u) {
        return y;
    }
    return 0u;
}

verified unsigned true_else_reads_the_initializer(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    if (unsigned y = x + 1u; y > 6u) {
        return y;
    } else {
        return y;
    }
}

verified unsigned true_switch_reads_its_initializer(unsigned x)
    ensures (result == x % 2u)
{
    switch (unsigned parity = x % 2u; parity) {
        case 0u:
            return 0u;
        default:
            return 1u;
    }
}

verified unsigned false_switch_tests_the_parameter(unsigned x)
    ensures (result == (x == 0u ? 0u : 1u))
{
    switch (unsigned parity = x % 2u; parity) {
        case 0u:
            return 0u;
        default:
            return 1u;
    }
}

verified unsigned true_comma_runs_its_left_side_first(unsigned x)
    expects (x < 100u)
    ensures (result == x + 2u)
{
    unsigned y = (x += 1u, x + 1u);
    return y;
}

verified unsigned false_comma_reads_the_old_value(unsigned x)
    expects (x < 100u)
    ensures (result == x + 1u)
{
    unsigned y = (x += 1u, x + 1u);
    return y;
}

verified unsigned true_comma_keeps_the_write(unsigned x)
    expects (x < 100u)
    ensures (result == 2u * x + 3u)
{
    unsigned before = x;
    unsigned y = (x += 1u, x + 1u);
    return before + y + 1u;
}
