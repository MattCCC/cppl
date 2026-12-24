// SPEC: LOOP-002, LOOP-005, LOOP-006
// Loops at their boundaries: no turn, one turn, an exit from the middle, a
// measure that does not go down.

verified unsigned true_counts(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        ++i;
    }
    return i;
}

verified unsigned false_counts_one_too_many(unsigned n)
    ensures (result == n + 1u)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        ++i;
    }
    return i;
}

verified unsigned false_invariant_fails_on_entry(unsigned n)
    ensures (result <= n)
{
    unsigned i = 1u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        ++i;
    }
    return i;
}

verified unsigned false_invariant_is_not_kept(unsigned n)
    ensures (result <= n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i += 2u;
    }
    return i;
}

verified unsigned false_measure_stands_still(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n)
    {
        ++i;
    }
    return i;
}

verified unsigned false_measure_goes_up(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (i)
    {
        ++i;
    }
    return i;
}

verified unsigned true_body_never_runs()
    ensures (result == 7u)
{
    unsigned x = 7u;
    while (x < 3u)
        invariant (x == 7u)
        decreases (x)
    {
        x = 0u;
    }
    return x;
}

verified unsigned true_do_while_runs_once()
    ensures (result == 1u)
{
    unsigned turns = 0u;
    do
        invariant (turns == 0u)
        decreases (1u - turns)
    {
        ++turns;
    } while (turns < 1u);
    return turns;
}

verified unsigned true_break_leaves_the_condition_true(unsigned n)
    ensures (result <= n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 5u) {
            break;
        }
        ++i;
    }
    return i;
}

verified unsigned false_break_reaches_the_end(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 5u) {
            break;
        }
        ++i;
    }
    return i;
}

verified unsigned false_continue_skips_the_step(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 5u) {
            continue;
        }
        ++i;
    }
    return i;
}

verified unsigned true_for_step_runs_after_continue(unsigned n)
    ensures (result <= n)
{
    unsigned odd = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && odd <= i)
        decreases (n - i)
    {
        if (i % 2u == 0u) {
            continue;
        }
        ++odd;
    }
    return odd;
}

verified unsigned true_nested(unsigned rows, unsigned columns)
    ensures (result == rows)
{
    unsigned done = 0u;
    for (unsigned r = 0u; r < rows; ++r)
        invariant (r <= rows && done == r)
        decreases (rows - r)
    {
        for (unsigned c = 0u; c < columns; ++c)
            invariant (c <= columns)
            decreases (columns - c)
        {
        }
        ++done;
    }
    return done;
}

verified unsigned true_counts_down(unsigned n)
    ensures (result == 0u)
{
    unsigned i = n;
    while (i != 0u)
        invariant (i <= n)
        decreases (i)
    {
        --i;
    }
    return i;
}

// `i >= 0u` never fails, so this loop does not end.
verified unsigned false_counts_down_past_zero(unsigned n)
    ensures (result == 0u)
{
    unsigned i = n;
    while (i >= 0u)
        invariant (true)
        decreases (i)
    {
        --i;
    }
    return 0u;
}

verified unsigned true_sum_of_the_first(unsigned n)
    expects (n <= 1000u)
    ensures (result * 2u == n * (n + 1u))
{
    unsigned total = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && total * 2u == i * (i + 1u))
        decreases (n - i)
    {
        total += i + 1u;
    }
    return total;
}
