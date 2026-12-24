// SPEC: EXCEPT-001, CONTRACT-009
// A postcondition speaks of a normal return, and what is caught returns
// normally.

verified unsigned true_throwing_path_owes_nothing(unsigned x)
    ensures (result == x && x < 10u)
{
    if (x >= 10u) {
        throw 1;
    }
    return x;
}

verified unsigned true_caught(unsigned x)
    ensures (result == 0u || result == x)
{
    try {
        return true_throwing_path_owes_nothing(x);
    } catch (int) {
        return 0u;
    }
}

verified unsigned false_caught_value_is_forgotten(unsigned x)
    ensures (result == x)
{
    try {
        return true_throwing_path_owes_nothing(x);
    } catch (...) {
        return 0u;
    }
}

verified unsigned false_change_before_the_throw_is_undone(unsigned x)
    ensures (result == 1u)
{
    unsigned state = 1u;
    try {
        state = 2u;
        true_throwing_path_owes_nothing(x);
    } catch (...) {
        return state;
    }
    return 1u;
}

verified unsigned true_change_before_the_throw_stays(unsigned x)
    ensures (result == 1u || result == 2u)
{
    unsigned state = 1u;
    try {
        state = 2u;
        true_throwing_path_owes_nothing(x);
    } catch (...) {
        return state;
    }
    return 1u;
}

verified unsigned true_first_matching_handler()
    ensures (result == 1u)
{
    try {
        throw 5;
    } catch (unsigned) {
        return 3u;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned false_handler_converts()
    ensures (result == 3u)
{
    try {
        throw 5;
    } catch (unsigned) {
        return 3u;
    } catch (int) {
        return 1u;
    }
}

verified int true_thrown_value()
    ensures (result == 5)
{
    try {
        throw 5;
    } catch (int value) {
        return value;
    }
}
