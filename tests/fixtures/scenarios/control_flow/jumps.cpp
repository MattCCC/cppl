// Where a jump goes: `continue` in a `do` to its condition, `break` out of the
// innermost loop only, `goto` to its label with the variables of the blocks it
// leaves destroyed.
//
// SPEC: STMT-007, CONSTRUCT-096, CONSTRUCT-097, CONSTRUCT-099, CONSTRUCT-100

namespace jumps {

// `continue` evaluates the condition: the loop ends after one turn.
verified unsigned true_continue_reads_the_condition()
    ensures (result == 1u)
{
    unsigned turns = 0u;
    do
        invariant (turns == 0u)
    {
        turns += 1u;
        if (turns == 1u) {
            continue;
        }
        turns = 100u;
    } while (turns == 0u);
    return turns;
}

// The step of a `for` runs after `continue` as after any turn.
verified unsigned true_continue_runs_the_step(unsigned n)
    expects (n <= 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    for (; i < n; ++i)
        invariant (i <= n)
    {
        if (i == 5u) {
            continue;
        }
    }
    return i;
}

verified unsigned true_break_skips_the_step(unsigned n)
    expects (n == 10u)
    ensures (result <= 10u)
{
    unsigned i = 0u;
    for (; i < n; ++i)
        invariant (i <= n)
    {
        if (i == 5u) {
            break;
        }
    }
    return i;
}

verified unsigned false_break_skips_the_step(unsigned n)
    expects (n == 10u)
    ensures (result == 10u)
{
    unsigned i = 0u;
    for (; i < n; ++i)
        invariant (i <= n)
    {
        if (i == 5u) {
            break;
        }
    }
    return i;
}

verified unsigned true_break_leaves_the_inner_loop()
    ensures (result == 3u)
{
    unsigned outer = 0u;
    while (outer < 3u)
        invariant (outer <= 3u)
    {
        unsigned inner = 0u;
        while (inner < 10u)
            invariant (inner <= 10u)
        {
            if (inner == 2u) {
                break;
            }
            ++inner;
        }
        ++outer;
    }
    return outer;
}

verified unsigned false_break_leaves_both_loops()
    ensures (result == 0u)
{
    unsigned outer = 0u;
    while (outer < 3u)
        invariant (outer <= 3u)
    {
        unsigned inner = 0u;
        while (inner < 10u)
            invariant (inner <= 10u)
        {
            if (inner == 2u) {
                break;
            }
            ++inner;
        }
        ++outer;
    }
    return outer;
}

verified unsigned true_goto_past_an_assignment(bool skip)
    ensures (result == (skip ? 1u : 2u))
{
    unsigned value = 1u;
    if (skip) {
        goto done;
    }
    value = 2u;
done:
    return value;
}

verified unsigned false_goto_runs_what_it_passes(bool skip)
    ensures (result == 2u)
{
    unsigned value = 1u;
    if (skip) {
        goto done;
    }
    value = 2u;
done:
    return value;
}

// Out of two loops at once.
verified unsigned true_goto_leaves_both_loops()
    ensures (result <= 3u)
{
    unsigned outer = 0u;
    while (outer < 3u)
        invariant (outer <= 3u)
    {
        unsigned inner = 0u;
        while (inner < 10u)
            invariant (inner <= 10u && outer < 3u)
        {
            if (inner == 2u) {
                goto done;
            }
            ++inner;
        }
        ++outer;
    }
done:
    return outer;
}

// Behind the loop its condition is false, unless a `break` left it.
verified unsigned true_condition_is_false_behind(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i <= n)
        decreases (n - i)
    {
        ++i;
    }
    return i;
}

verified unsigned false_condition_is_false_behind_a_break(unsigned n)
    expects (n > 3u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i != n)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 3u) {
            break;
        }
        ++i;
    }
    return i;
}

} // namespace jumps
