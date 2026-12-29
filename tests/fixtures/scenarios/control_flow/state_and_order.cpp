// SPEC: DEFINEDBEHAVIOR-001
// What is evaluated and what is not, where a jump lands, and what outlives a
// call.

unsigned calls = 0u;

verified unsigned false_global_still_has_its_initial_value()
    ensures (result == 0u)
{
    return calls;
}

verified unsigned false_static_local_starts_over()
    ensures (result == 1u)
{
    static unsigned issued = 0u;
    ++issued;
    return issued;
}

verified unsigned true_constant_static_local()
    ensures (result == 3u)
{
    static const unsigned kept = 3u;
    return kept;
}

verified unsigned true_right_operand_runs_only_after_a_true_left(bool a)
    ensures (result == (a ? 1u : 0u))
{
    unsigned n = 0u;
    if (a && ++n > 0u) {
    }
    return n;
}

verified unsigned false_right_operand_always_runs(bool a)
    ensures (result == 1u)
{
    unsigned n = 0u;
    if (a && ++n > 0u) {
    }
    return n;
}

verified unsigned true_right_operand_runs_only_after_a_false_left(bool a)
    ensures (result == (a ? 0u : 1u))
{
    unsigned n = 0u;
    if (a || ++n > 0u) {
    }
    return n;
}

verified unsigned true_comma_gives_its_right_operand()
    ensures (result == 2u)
{
    unsigned n = 0u;
    return (n = 1u, n + 1u);
}

verified unsigned true_continue_runs_the_step(unsigned n)
    ensures (result == n)
{
    unsigned steps = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && steps == i)
        decreases (n - i)
    {
        ++steps;
        continue;
    }
    return steps;
}

verified unsigned true_break_skips_the_step(unsigned n)
    expects (n > 5u)
    ensures (result == 5u)
{
    unsigned i = 0u;
    for (; i < n; ++i)
        invariant (i <= 5u)
        decreases (n - i)
    {
        if (i == 5u) {
            break;
        }
    }
    return i;
}

verified unsigned false_break_runs_the_step(unsigned n)
    expects (n > 5u)
    ensures (result == 6u)
{
    unsigned i = 0u;
    for (; i < n; ++i)
        invariant (i <= 5u)
        decreases (n - i)
    {
        if (i == 5u) {
            break;
        }
    }
    return i;
}

verified unsigned true_case_falls_into_the_next(unsigned k)
    ensures (result == (k == 0u ? 3u : (k == 1u ? 2u : 0u)))
{
    unsigned r = 0u;
    switch (k) {
        case 0u:
            r += 1u;
            [[fallthrough]];
        case 1u:
            r += 2u;
            break;
        default:
            break;
    }
    return r;
}

verified unsigned false_case_ends_by_itself(unsigned k)
    ensures (result <= 2u)
{
    unsigned r = 0u;
    switch (k) {
        case 0u:
            r += 1u;
            [[fallthrough]];
        case 1u:
            r += 2u;
            break;
        default:
            break;
    }
    return r;
}

verified unsigned true_default_stands_first(unsigned k)
    ensures (result == (k == 1u || k == 2u ? 2u : 12u))
{
    unsigned r = 0u;
    switch (k) {
        default:
            r = 10u;
            [[fallthrough]];
        case 1u:
            r += 2u;
            break;
        case 2u:
            r = 2u;
            break;
    }
    return r;
}

verified unsigned false_default_stands_first_and_ends(unsigned k)
    ensures (result == (k == 1u || k == 2u ? 2u : 10u))
{
    unsigned r = 0u;
    switch (k) {
        default:
            r = 10u;
            [[fallthrough]];
        case 1u:
            r += 2u;
            break;
        case 2u:
            r = 2u;
            break;
    }
    return r;
}

verified unsigned true_break_leaves_one_loop()
    ensures (result == 3u)
{
    unsigned outer = 0u;
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (i <= 3u && outer == i)
        decreases (3u - i)
    {
        for (unsigned j = 0u; j < 3u; ++j)
            invariant (j <= 3u)
            decreases (3u - j)
        {
            break;
        }
        ++outer;
    }
    return outer;
}

verified void writes_its_copy(unsigned n)
    ensures (true)
{
    n = 9u;
}

verified unsigned true_argument_by_value_is_kept()
    ensures (result == 1u)
{
    unsigned x = 1u;
    writes_its_copy(x);
    return x;
}

verified unsigned true_inner_name_hides_the_outer()
    ensures (result == 1u)
{
    unsigned x = 1u;
    {
        unsigned x = 2u;
        x = 3u;
    }
    return x;
}

verified unsigned false_inner_write_reaches_the_outer()
    ensures (result == 3u)
{
    unsigned x = 1u;
    {
        unsigned x = 2u;
        x = 3u;
    }
    return x;
}

verified unsigned true_no_iteration(unsigned n)
    ensures (result == 0u)
{
    unsigned r = 0u;
    for (unsigned i = n; i < n; ++i)
        invariant (i >= n && r == 0u)
        decreases (n - i)
    {
        r = 1u;
    }
    return r;
}

verified unsigned false_countdown_past_zero(unsigned n)
    ensures (true)
{
    unsigned s = 0u;
    for (unsigned i = n; i >= 0u; --i)
        invariant (true)
        decreases (i)
    {
        ++s;
    }
    return s;
}

verified unsigned true_countdown_to_zero(unsigned n)
    ensures (result == n)
{
    unsigned s = 0u;
    for (unsigned i = n; i > 0u; --i)
        invariant (i <= n && s == n - i)
        decreases (i)
    {
        ++s;
    }
    return s;
}

verified unsigned true_condition_with_a_write_runs_once_more(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    unsigned tests = 0u;
    unsigned i = 0u;
    while (++tests > 0u && i < n)
        invariant (i <= n && tests == i)
        decreases (n - i)
    {
        ++i;
    }
    return tests;
}

verified unsigned false_condition_with_a_write_runs_as_often_as_the_body(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned tests = 0u;
    unsigned i = 0u;
    while (++tests > 0u && i < n)
        invariant (i <= n && tests == i)
        decreases (n - i)
    {
        ++i;
    }
    return tests;
}

verified unsigned true_initializer_of_a_branch(unsigned n)
    ensures (result == (n > 5u ? n : 0u))
{
    if (const unsigned kept = n; kept > 5u) {
        return kept;
    }
    return 0u;
}

verified unsigned false_unreachable_default(unsigned k)
    expects (k < 2u)
    ensures (result == 1u)
{
    switch (k) {
        case 0u:
            return 1u;
        case 1u:
            return 2u;
        default:
            return 1u;
    }
}
