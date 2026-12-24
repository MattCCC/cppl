// SPEC: STMT-002, EXPR-015
// Every path is looked at: `switch` with and without `break`, conditions with
// effects, early returns, the comma, declarations in conditions.

verified unsigned true_fallthrough(unsigned x)
    ensures (x != 1u || result == 5u)
{
    unsigned r = 0u;
    switch (x) {
        case 1u:
            r += 2u;
            [[fallthrough]];
        case 2u:
            r += 3u;
            break;
        default:
            r = 9u;
    }
    return r;
}

verified unsigned false_fallthrough_stops(unsigned x)
    ensures (x != 1u || result == 2u)
{
    unsigned r = 0u;
    switch (x) {
        case 1u:
            r += 2u;
            [[fallthrough]];
        case 2u:
            r += 3u;
            break;
        default:
            r = 9u;
    }
    return r;
}

verified unsigned true_default_in_the_middle(unsigned x)
    ensures (x != 7u || result == 3u)
{
    switch (x) {
        case 0u:
            return 1u;
        default:
            return 3u;
        case 1u:
            return 2u;
    }
}

verified unsigned false_missing_default_does_nothing(unsigned x)
    ensures (result == 1u)
{
    unsigned r = 0u;
    switch (x) {
        case 0u:
            r = 1u;
            break;
    }
    return r;
}

verified unsigned true_right_side_not_evaluated()
    ensures (result == 0u)
{
    unsigned x = 0u;
    if (x != 0u && ++x == 1u) {
        return 9u;
    }
    return x;
}

verified unsigned true_right_side_evaluated()
    ensures (result == 1u)
{
    unsigned x = 0u;
    if (x == 0u && ++x == 1u) {
        return x;
    }
    return 9u;
}

verified unsigned false_right_side_of_or_always_runs(unsigned a)
    ensures (result == 1u)
{
    unsigned x = 0u;
    if (a == 0u || ++x == 1u) {
        return x;
    }
    return 1u;
}

verified unsigned true_comma_yields_the_last()
    ensures (result == 2u)
{
    unsigned x = 1u;
    return (++x, x);
}

verified unsigned true_one_arm_of_the_conditional(bool pick)
    ensures (result == 1u)
{
    unsigned a = 0u;
    unsigned b = 0u;
    pick ? ++a : ++b;
    return a + b;
}

verified unsigned true_condition_declares(unsigned x)
    ensures (result <= 1u)
{
    if (const unsigned half = x / 2u; half == 0u) {
        return x;
    }
    return 0u;
}

verified unsigned true_nested_returns(unsigned x)
    ensures (result <= 3u)
{
    if (x > 3u) {
        if (x > 10u) {
            return 3u;
        }
        return 2u;
    }
    return x;
}

verified unsigned false_one_path_is_forgotten(unsigned x)
    ensures (result <= 3u)
{
    if (x > 3u) {
        if (x > 10u) {
            return 3u;
        }
    }
    return x;
}

verified unsigned true_dangling_else(unsigned x)
    ensures (x != 0u || result == 1u)
{
    if (x == 0u)
        if (x > 5u)
            return 2u;
        else
            return 1u;
    return 3u;
}

verified bool true_de_morgan(bool a, bool b)
    ensures (result == true)
{
    return !(a && b) == (!a || !b);
}

verified bool false_and_binds_like_or(bool a, bool b, bool c)
    ensures (result == ((a || b) && c))
{
    return a || b && c;
}
