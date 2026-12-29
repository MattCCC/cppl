// SPEC: VERIFIED-014, ARITH-003
// A branch the known values never take proves whatever is claimed on it, and
// only such a branch does.

verified bool true_remainder_of_a_known_value_is_no_condition(unsigned v)
    expects (v == 64u)
    ensures (!result)
{
    return (v % v) && (v > 1u);
}

verified bool false_remainder_of_a_known_value_is_a_condition(unsigned v)
    expects (v == 64u)
    ensures (!result)
{
    return (v % 5u) && (v > 1u);
}

verified bool true_branch_on_a_false_condition(unsigned v)
    expects (v == 64u)
    ensures (!result)
{
    if (v % v) {
        return v > 1u;
    }
    return false;
}

verified bool false_branch_on_a_true_condition(unsigned v)
    expects (v == 64u)
    ensures (!result)
{
    if (v % 3u) {
        return v > 1u;
    }
    return false;
}

verified bool true_difference_of_a_known_value(unsigned v)
    expects (v == 64u)
    ensures (!result)
{
    return (v - v) && (v > 1u);
}

verified bool true_two_known_values(unsigned v, unsigned short w)
    expects (v == 64u && w == 1)
    ensures (!result)
{
    return (v % v) && (v > static_cast<unsigned>(w));
}

verified bool false_two_known_values(unsigned v, unsigned short w)
    expects (v == 64u && w == 1)
    ensures (!result)
{
    return (v % 7u) && (v > static_cast<unsigned>(w));
}

verified unsigned true_shift_of_a_known_value_selects_the_arm(unsigned v)
    expects (v == 3u)
    ensures (result == 5u)
{
    if ((1u << v) & 7u) {
        return 9u;
    }
    return 5u;
}

verified unsigned false_shift_of_a_known_value_selects_the_other_arm(unsigned v)
    expects (v == 2u)
    ensures (result == 5u)
{
    if ((1u << v) & 7u) {
        return 9u;
    }
    return 5u;
}

// A value that is only bounded leaves both branches open.
verified bool false_bounded_value_is_not_known(unsigned v)
    expects (v >= 64u)
    ensures (!result)
{
    return (v % 64u) && (v > 1u);
}

verified unsigned true_nested_conditions_on_known_values(unsigned a, unsigned b)
    expects (a == 12u && b == 5u)
    ensures (result == 2u)
{
    if (a & b) {
        if ((a ^ b) == 9u) {
            return 2u;
        }
        return 3u;
    }
    return 4u;
}

verified unsigned false_nested_conditions_on_known_values(unsigned a, unsigned b)
    expects (a == 12u && b == 5u)
    ensures (result == 3u)
{
    if (a & b) {
        if ((a ^ b) == 9u) {
            return 2u;
        }
        return 3u;
    }
    return 4u;
}
