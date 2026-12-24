// Where C++ does say what comes first: `&&`, `||`, `,` and `?:` from the left
// and only as far as needed, the elements of a braced list in order, and since
// C++17 the right side of an assignment and the left side of a shift.
//
// SPEC: EXPR-002, EXPR-015, EXPR-017, EXPR-020, ARITH-009
// STANDARDS: c++17 c++20 c++23

namespace sequenced {

struct Pair {
    unsigned first;
    unsigned second;
};

verified bool true_and_guards_the_right(unsigned (&a)[4], unsigned i)
    ensures (result == (i < 4u && a[i] == 0u))
{
    return i < 4u && a[i] == 0u;
}

verified bool false_and_guards_the_left(unsigned (&a)[4], unsigned i)
    ensures (!result || i < 4u)
{
    return a[i] == 0u && i < 4u;
}

verified bool true_or_guards_the_right(unsigned a, unsigned b)
    ensures (result == (b == 0u || a / b > 1u))
{
    return b == 0u || a / b > 1u;
}

verified bool false_or_with_the_wrong_guard(unsigned a, unsigned b)
    ensures (result || b != 0u)
{
    return b != 0u || a / b > 1u;
}

verified unsigned true_only_one_arm_runs(bool chosen)
    ensures (result == (chosen ? 1u : 10u))
{
    unsigned left = 0u;
    unsigned right = 0u;
    chosen ? ++left : right += 10u;
    return left + right;
}

// The right operand is not evaluated, so nothing is counted.
verified unsigned true_skipped_operand_has_no_effect()
    ensures (result == 0u)
{
    unsigned count = 0u;
    const bool any = false && ++count != 0u;
    const bool all = true || ++count != 0u;
    return any || !all ? 100u : count;
}

verified unsigned false_skipped_operand_has_an_effect()
    ensures (result == 1u)
{
    unsigned count = 0u;
    const bool any = false && ++count != 0u;
    return any ? 100u : count;
}

verified unsigned true_comma_runs_the_left_first(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    return n += 1u, n;
}

// The elements of a braced list are evaluated in order, commas between
// arguments are no such order.
verified unsigned true_braces_in_order()
    ensures (result == 12u)
{
    unsigned n = 0u;
    const Pair p{++n, ++n};
    return p.first * 10u + p.second;
}

verified unsigned false_braces_in_the_other_order()
    ensures (result == 21u)
{
    unsigned n = 0u;
    const Pair p{++n, ++n};
    return p.first * 10u + p.second;
}

verified unsigned true_condition_before_the_body(unsigned n)
    expects (n == 3u)
    ensures (result == 2u)
{
    if (--n == 2u) {
        return n;
    }
    return 9u;
}

// A full expression ends before the next one begins.
verified unsigned true_statements_in_order(unsigned n)
    expects (n == 1u)
    ensures (result == 6u)
{
    n += 1u;
    n *= 3u;
    return n;
}

verified unsigned true_step_of_a_for_after_the_body()
    ensures (result == 0u)
{
    unsigned seen = 5u;
    for (unsigned i = 0u; i < 1u; ++i)
        invariant (i <= 1u && (i == 0u || seen == 0u))
    {
        seen = i;
    }
    return seen;
}

} // namespace sequenced
