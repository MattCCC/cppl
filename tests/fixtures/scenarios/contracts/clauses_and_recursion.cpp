// Several clauses of one contract, a contract that names a constant or the
// value a reference had on entry, and a function that calls itself or is
// called through another.

constexpr unsigned limit = 10u;

verified unsigned true_constant_in_a_contract(unsigned x)
    expects (x <= limit)
    ensures (result <= limit + 1u)
{
    return x + 1u;
}

verified unsigned false_constant_in_a_contract(unsigned x)
    expects (x <= limit)
    ensures (result <= limit)
{
    return x + 1u;
}

verified unsigned true_both_results_hold(unsigned x)
    expects (x < 100u)
    ensures (result > x)
    ensures (result <= x + 1u)
{
    return x + 1u;
}

verified unsigned false_second_result_fails(unsigned x)
    expects (x < 100u)
    ensures (result > x)
    ensures (result > x + 1u)
{
    return x + 1u;
}

verified unsigned true_both_requirements_are_known(unsigned x, unsigned y)
    expects (x < 100u)
    expects (y < 100u)
    ensures (result < 200u)
{
    return x + y;
}

verified unsigned true_calls_itself(unsigned n)
    expects (n <= 20u)
    ensures (result == n)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return true_calls_itself(n - 1u) + 1u;
}

verified unsigned false_calls_itself_with_the_same_argument(unsigned n)
    expects (n <= 20u)
    ensures (result == n)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return false_calls_itself_with_the_same_argument(n) + 0u;
}

verified unsigned true_called_through_the_other(unsigned n)
    expects (n <= 20u)
    ensures (result == 0u)
    decreases (n);

verified unsigned true_calls_the_other(unsigned n)
    expects (n <= 20u)
    ensures (result == 0u)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return true_called_through_the_other(n - 1u);
}

verified unsigned true_called_through_the_other(unsigned n)
    expects (n <= 20u)
    ensures (result == 0u)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return true_calls_the_other(n - 1u);
}

verified void true_one_more_than_on_entry(unsigned& x)
    expects (x < 100u)
    ensures (x == old(x) + 1u)
{
    x += 1u;
}

verified void false_same_as_on_entry(unsigned& x)
    expects (x < 100u)
    ensures (x == old(x))
{
    x += 1u;
}

verified unsigned true_caller_reads_the_entry_value()
    ensures (result == 5u)
{
    unsigned v = 4u;
    true_one_more_than_on_entry(v);
    return v;
}

verified unsigned true_entry_value_of_each_call()
    ensures (result == 6u)
{
    unsigned v = 4u;
    true_one_more_than_on_entry(v);
    true_one_more_than_on_entry(v);
    return v;
}

verified unsigned false_requirement_is_not_met()
    ensures (result == 201u)
{
    unsigned v = 200u;
    true_one_more_than_on_entry(v);
    return v;
}

verified bool true_result_stated_twice(unsigned x)
    ensures (result == (x % 2u == 0u))
    ensures (result ? x % 2u == 0u : x % 2u == 1u)
{
    return x % 2u == 0u;
}

verified unsigned true_requirement_of_one_branch(unsigned x, bool keep)
    expects (keep ? x < 100u : true)
    ensures (keep ? result == x + 1u : result == 0u)
{
    if (keep) {
        return x + 1u;
    }
    return 0u;
}

verified int true_negation_within_bounds(int x)
    expects (x > -100 && x < 100)
    ensures (result == -x)
    ensures (result > -100 && result < 100)
{
    return -x;
}

verified int false_negation_of_any_value(int x)
    ensures (result == -x)
{
    return -x;
}
