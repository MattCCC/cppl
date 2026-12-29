// SPEC: EXCEPT-001, VERIFIED-027
// An exception thrown in a loop leaves it with what that turn knew, and a
// handler inside a loop ends one turn, not the loop.

struct Error {
    unsigned code;
};

verified void refuses_two(unsigned i)
    ensures (i != 2u)
{
    if (i == 2u) {
        throw 1;
    }
}

verified unsigned true_object_carries_the_turn_it_left()
    ensures (result == 3u)
{
    unsigned i = 0u;
    unsigned seen = 9u;
    try {
        while (true)
            invariant (i <= 3u)
            decreases (3u - i)
        {
            if (i == 3u) {
                throw Error{i};
            }
            ++i;
        }
    } catch (Error& error) {
        seen = error.code;
    }
    return seen;
}

verified unsigned false_object_carries_an_earlier_turn()
    ensures (result == 2u)
{
    unsigned i = 0u;
    unsigned seen = 9u;
    try {
        while (true)
            invariant (i <= 3u)
            decreases (3u - i)
        {
            if (i == 3u) {
                throw Error{i};
            }
            ++i;
        }
    } catch (Error& error) {
        seen = error.code;
    }
    return seen;
}

verified unsigned true_handler_in_a_turn_lets_the_loop_go_on()
    ensures (result == 4u)
{
    unsigned i = 0u;
    unsigned caught = 0u;
    while (i < 4u)
        invariant (i <= 4u && caught == i)
        decreases (4u - i)
    {
        try {
            throw Error{i};
        } catch (Error& error) {
            caught = error.code + 1u;
        }
        ++i;
    }
    return caught;
}

verified unsigned false_handler_in_a_turn_ends_the_loop()
    ensures (result == 1u)
{
    unsigned i = 0u;
    unsigned caught = 0u;
    while (i < 4u)
        invariant (i <= 4u && caught == i)
        decreases (4u - i)
    {
        try {
            throw Error{i};
        } catch (Error& error) {
            caught = error.code + 1u;
        }
        ++i;
    }
    return caught;
}

verified unsigned true_only_some_turns_throw(unsigned n)
    expects (n <= 10u)
    ensures (result <= n)
{
    unsigned i = 0u;
    unsigned thrown = 0u;
    while (i < n)
        invariant (i <= n && thrown <= i)
        decreases (n - i)
    {
        try {
            if (i % 2u == 1u) {
                throw 1;
            }
        } catch (int) {
            ++thrown;
        }
        ++i;
    }
    return thrown;
}

verified unsigned false_every_turn_throws(unsigned n)
    expects (n <= 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    unsigned thrown = 0u;
    while (i < n)
        invariant (i <= n && thrown <= i)
        decreases (n - i)
    {
        try {
            if (i % 2u == 1u) {
                throw 1;
            }
        } catch (int) {
            ++thrown;
        }
        ++i;
    }
    return thrown;
}

verified unsigned true_handler_ends_the_loop()
    ensures (result == 2u)
{
    unsigned i = 0u;
    while (i < 5u)
        invariant (i <= 2u)
        decreases (5u - i)
    {
        try {
            if (i == 2u) {
                throw 1;
            }
        } catch (int) {
            break;
        }
        ++i;
    }
    return i;
}

verified unsigned false_loop_runs_past_the_handler_that_ends_it()
    ensures (result == 5u)
{
    unsigned i = 0u;
    while (i < 5u)
        invariant (i <= 5u)
        decreases (5u - i)
    {
        try {
            if (i == 2u) {
                throw 1;
            }
        } catch (int) {
            break;
        }
        ++i;
    }
    return i;
}

verified unsigned true_handler_skips_the_rest_of_the_turn()
    ensures (1u <= result && result <= 6u)
{
    unsigned i = 0u;
    unsigned skipped = 0u;
    while (i < 6u)
        invariant (i <= 6u && skipped <= i && (i < 2u || 1u <= skipped))
        decreases (6u - i)
    {
        ++i;
        try {
            if (i % 2u == 0u) {
                throw 1;
            }
        } catch (int) {
            ++skipped;
            continue;
        }
    }
    return skipped;
}

verified unsigned false_skipped_turns_are_counted()
    ensures (result == 6u)
{
    unsigned i = 0u;
    unsigned done = 0u;
    while (i < 6u)
        invariant (i <= 6u && done <= i)
        decreases (6u - i)
    {
        ++i;
        try {
            if (i % 2u == 0u) {
                throw 1;
            }
        } catch (int) {
            continue;
        }
        ++done;
    }
    return done;
}

verified unsigned true_throw_leaves_both_loops()
    ensures (result == 12u)
{
    unsigned outer = 0u;
    unsigned inner = 0u;
    unsigned seen = 0u;
    try {
        while (outer < 3u)
            invariant (outer <= 1u)
            decreases (3u - outer)
        {
            inner = 0u;
            while (inner < 5u)
                invariant (inner <= 5u && outer <= 1u && (outer != 1u || inner <= 2u))
                decreases (5u - inner)
            {
                if (outer == 1u && inner == 2u) {
                    throw Error{outer * 10u + inner};
                }
                ++inner;
            }
            ++outer;
        }
    } catch (Error& error) {
        seen = error.code;
    }
    return seen;
}

verified unsigned false_throw_leaves_the_inner_loop_only()
    ensures (result == 0u)
{
    unsigned outer = 0u;
    unsigned inner = 0u;
    unsigned seen = 0u;
    try {
        while (outer < 3u)
            invariant (outer <= 3u)
            decreases (3u - outer)
        {
            inner = 0u;
            while (inner < 5u)
                invariant (inner <= 5u && outer < 3u)
                decreases (5u - inner)
            {
                if (outer == 1u && inner == 2u) {
                    throw Error{outer * 10u + inner};
                }
                ++inner;
            }
            ++outer;
        }
    } catch (Error& error) {
        seen = error.code;
    }
    return seen;
}

verified unsigned true_call_that_returned_met_its_postcondition()
    ensures (result <= 2u)
{
    unsigned i = 0u;
    try {
        while (i < 4u)
            invariant (i <= 2u)
            decreases (4u - i)
        {
            refuses_two(i);
            ++i;
        }
    } catch (int) {
    }
    return i;
}

verified unsigned false_call_returned_where_it_cannot()
    ensures (result == 3u)
{
    unsigned i = 0u;
    try {
        while (i < 4u)
            invariant (i <= 4u)
            decreases (4u - i)
        {
            refuses_two(i);
            ++i;
        }
    } catch (int) {
    }
    return i;
}

verified unsigned true_loop_in_a_handler_starts_from_the_object()
    ensures (result == 5u)
{
    unsigned i = 0u;
    try {
        throw Error{2u};
    } catch (Error& error) {
        i = error.code;
        while (i < 5u)
            invariant (2u <= i && i <= 5u)
            decreases (5u - i)
        {
            ++i;
        }
    }
    return i;
}

verified unsigned false_loop_in_a_handler_starts_from_zero()
    ensures (result == 3u)
{
    unsigned i = 0u;
    unsigned turns = 0u;
    try {
        throw Error{2u};
    } catch (Error& error) {
        i = error.code;
        while (i < 5u)
            invariant (2u <= i && i <= 5u && turns + 2u == i)
            decreases (5u - i)
        {
            ++i;
            ++turns;
        }
    }
    return turns + 2u;
}

verified unsigned true_loop_in_a_handler_writes_the_object()
    ensures (result == 5u)
{
    unsigned seen = 0u;
    try {
        throw Error{2u};
    } catch (Error& error) {
        while (error.code < 5u)
            invariant (error.code <= 5u)
            decreases (5u - error.code)
        {
            ++error.code;
        }
        seen = error.code;
    }
    return seen;
}

verified unsigned false_loop_in_a_handler_leaves_the_object()
    ensures (result == 2u)
{
    unsigned seen = 0u;
    try {
        throw Error{2u};
    } catch (Error& error) {
        while (error.code < 5u)
            invariant (error.code <= 5u)
            decreases (5u - error.code)
        {
            ++error.code;
        }
        seen = error.code;
    }
    return seen;
}
