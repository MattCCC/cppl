// SPEC: CONTRACT-001, CONTRACT-002, CONTRACT-003, GHOST-001
// What a contract speaks of: entry values, results, ghosts, the caller's duty.

verified void true_old_is_the_entry_value(unsigned& x)
    ensures (x == old(x) + 2u)
{
    ++x;
    ++x;
}

verified void false_old_is_the_value_before_the_last_step(unsigned& x)
    ensures (x == old(x) + 1u)
{
    ++x;
    ++x;
}

verified unsigned true_old_of_an_expression(unsigned& x)
    ensures (result == old(x * 2u))
{
    const unsigned twice = x * 2u;
    x = 0u;
    return twice;
}

// A parameter taken by value is named by its entry value in a postcondition.
verified unsigned true_parameter_changed_in_the_body(unsigned x)
    ensures (result == x + 1u)
{
    x = x + 1u;
    return x;
}

verified unsigned half(unsigned x)
    expects (x % 2u == 0u)
    ensures (result * 2u == x)
{
    return x / 2u;
}

verified unsigned false_caller_owes_the_premise(unsigned x)
    ensures (true)
{
    return half(x);
}

verified unsigned true_caller_shows_the_premise(unsigned x)
    ensures (true)
{
    if (x % 2u == 0u) {
        return half(x);
    }
    return 0u;
}

// Only the contract is known of a callee, never its body.
verified unsigned at_least_one()
    ensures (result >= 1u)
{
    return 5u;
}

verified unsigned false_body_of_the_callee_is_known()
    ensures (result == 5u)
{
    return at_least_one();
}

verified unsigned false_contradictory_premises_are_no_excuse(unsigned x)
    ensures (result == 1u)
{
    return x;
}

verified unsigned true_nobody_can_call_this(unsigned x)
    expects (x < 3u && x > 5u)
    ensures (result == 77u)
{
    return x;
}

verified unsigned false_calls_what_nobody_can(unsigned x)
    ensures (true)
{
    return true_nobody_can_call_this(x);
}

verified unsigned true_ghost_remembers(unsigned x)
    ensures (result == x)
{
    ghost unsigned before = x;
    unsigned y = x;
    y = y + 1u;
    y = y - 1u;
    return y;
}

verified void true_several_clauses(unsigned& a, unsigned b)
    expects (b < 10u)
    expects (b > 2u)
    ensures (a > 2u)
    ensures (a < 10u)
{
    a = b;
}

verified void false_second_clause(unsigned& a, unsigned b)
    expects (b < 10u)
    ensures (a < 10u)
    ensures (a > 2u)
{
    a = b;
}

verified bool true_result_named_like_the_word(bool result_)
    ensures (result == result_)
{
    const bool old = result_;
    return old;
}
