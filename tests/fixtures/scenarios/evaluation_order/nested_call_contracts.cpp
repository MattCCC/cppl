// SPEC: EXPR-002
// C++ does not say which operand of `+` is evaluated first, nor in which order
// arguments are, so what one operand establishes is not there for the other.

verified unsigned check(unsigned x)
    ensures (x < 4u && result == 0u)
{
    if (x >= 4u) {
        throw 1;
    }
    return 0u;
}

verified unsigned small(unsigned x)
    expects (x < 4u)
    ensures (result < 4u)
{
    return x;
}

verified unsigned both(unsigned a, unsigned b)
    ensures (true)
{
    return a + b;
}

struct Meter {
    unsigned n = 0u;

    verified unsigned step(unsigned x)
        ensures (x < 4u && result == 0u)
    {
        if (x >= 4u) {
            throw 1;
        }
        n = 1u;
        return 0u;
    }
};

verified unsigned false_left_establishes_for_right(unsigned i)
    ensures (true)
{
    return check(i) + small(i);
}

verified unsigned false_right_establishes_for_left(unsigned i)
    ensures (true)
{
    return small(i) + check(i);
}

verified unsigned false_one_argument_establishes_for_another(unsigned i)
    ensures (true)
{
    return both(check(i), small(i));
}

verified unsigned false_element_beside_the_call(unsigned i)
    ensures (true)
{
    unsigned a[4] = {1u, 2u, 3u, 4u};
    return a[i] + check(i);
}

verified unsigned false_element_beside_a_member_call(unsigned i)
    ensures (true)
{
    unsigned a[4] = {1u, 2u, 3u, 4u};
    unsigned b[2] = {1u, 2u};
    Meter m;
    return a[i] + b[m.step(i)];
}

verified unsigned true_comma_orders(unsigned i)
    ensures (result < 4u)
{
    return (check(i), small(i));
}

verified unsigned true_statement_orders(unsigned i)
    ensures (result < 4u)
{
    const unsigned zero = check(i);
    return zero + small(i);
}

verified unsigned true_condition_orders(unsigned i)
    ensures (result < 4u)
{
    if (check(i) == 0u && small(i) < 4u) {
        return small(i);
    }
    return 0u;
}
