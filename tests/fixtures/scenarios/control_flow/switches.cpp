// A `switch` enters at the label of its value and runs on until something
// leaves it: through the next labels, past a `default` that stands in the
// middle, and out of a loop only where the statement that leaves says so.
//
// SPEC: STMT-003, CONSTRUCT-091

namespace switches {

enum class Light : unsigned char { red, amber, green };
enum Plain { first = 1, second, fifth = 5 };

verified unsigned true_falls_through(unsigned n)
    expects (n == 1u)
    ensures (result == 6u)
{
    unsigned sum = 0u;
    switch (n) {
        case 1u:
            sum += 1u;
            [[fallthrough]];
        case 2u:
            sum += 2u;
            [[fallthrough]];
        default:
            sum += 3u;
    }
    return sum;
}

verified unsigned false_stops_at_the_next_label(unsigned n)
    expects (n == 1u)
    ensures (result == 1u)
{
    unsigned sum = 0u;
    switch (n) {
        case 1u:
            sum += 1u;
            [[fallthrough]];
        case 2u:
            sum += 2u;
    }
    return sum;
}

// `default` is taken when no other label matches, wherever it stands, and what
// follows it in the text runs too.
verified unsigned true_default_in_the_middle(unsigned n)
    expects (n == 9u)
    ensures (result == 12u)
{
    unsigned sum = 0u;
    switch (n) {
        case 1u:
            sum += 1u;
            break;
        default:
            sum += 10u;
            [[fallthrough]];
        case 2u:
            sum += 2u;
            break;
        case 3u:
            sum += 3u;
    }
    return sum;
}

verified unsigned true_label_behind_the_default(unsigned n)
    expects (n == 3u)
    ensures (result == 3u)
{
    unsigned sum = 0u;
    switch (n) {
        default:
            sum += 10u;
            break;
        case 3u:
            sum += 3u;
    }
    return sum;
}

verified unsigned true_no_label_matches(unsigned n)
    expects (n > 5u)
    ensures (result == n)
{
    switch (n) {
        case 1u:
            return 0u;
        case 2u:
            return 0u;
    }
    return n;
}

verified unsigned false_some_label_matches(unsigned n)
    ensures (result == 0u)
{
    switch (n) {
        case 1u:
            return 0u;
        case 2u:
            return 0u;
    }
    return n;
}

// An enumeration may hold a value that none of its enumerators names, where its
// underlying type is fixed ([dcl.enum]/8).
verified unsigned false_enumerators_are_all_there_is(Light light)
    ensures (result < 3u)
{
    switch (light) {
        case Light::red:
            return 0u;
        case Light::amber:
            return 1u;
        case Light::green:
            return 2u;
    }
    return 3u;
}

verified unsigned true_enumerators_and_the_rest(Light light)
    ensures (result <= 3u)
{
    switch (light) {
        case Light::red:
            return 0u;
        case Light::amber:
            return 1u;
        case Light::green:
            return 2u;
    }
    return 3u;
}

verified int true_enumerator_values(Plain p)
    expects (p == second)
    ensures (result == 2)
{
    switch (p) {
        case first:
            return 1;
        case second:
            return p;
        case fifth:
            return 5;
    }
    return 0;
}

// `break` leaves the `switch`, `continue` the turn of the loop around it.
verified unsigned true_break_stays_in_the_loop(unsigned n)
    expects (n <= 100u)
    ensures (result == n)
{
    unsigned turns = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && turns == i)
    {
        switch (i) {
            case 3u:
                break;
            default:
                break;
        }
        turns += 1u;
    }
    return turns;
}

verified unsigned false_continue_only_leaves_the_switch(unsigned n)
    expects (n == 5u)
    ensures (result == 5u)
{
    unsigned turns = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && turns <= i)
    {
        switch (i) {
            case 3u:
                continue;
            default:
                break;
        }
        turns += 1u;
    }
    return turns;
}

// The value is promoted, the labels converted to that type.
verified unsigned true_narrow_operand(unsigned char c)
    expects (c == 255u)
    ensures (result == 1u)
{
    switch (c) {
        case 255:
            return 1u;
        default:
            return 0u;
    }
}

verified unsigned false_narrow_operand_is_negative(signed char c)
    expects (c == -1)
    ensures (result == 1u)
{
    switch (c) {
        case 255:
            return 1u;
        default:
            return 0u;
    }
}

verified unsigned true_declares_what_it_tests(unsigned n)
    expects (n < 50u)
    ensures (result <= 2u)
{
    switch (const unsigned half = n / 2u; half) {
        case 0u:
            return half;
        case 1u:
            return half;
        default:
            return 2u;
    }
}

verified unsigned true_nested(unsigned a, unsigned b)
    expects (a == 1u && b == 2u)
    ensures (result == 12u)
{
    switch (a) {
        case 1u:
            switch (b) {
                case 1u:
                    return 11u;
                case 2u:
                    return 12u;
            }
            return 10u;
        case 2u:
            return 20u;
    }
    return 0u;
}

} // namespace switches
