// SPEC: CLASS-044, CLASS-020, EXCEPT-001
// A guard's destructor is owed its precondition wherever it runs, runs once,
// and runs in the order the blocks end, while an exception passes too.

struct Reset {
    unsigned& place;

    verified explicit Reset(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Reset()
        ensures (place == 0u)
    {
        place = 0u;
    }
};

struct Raise {
    unsigned& place;

    verified explicit Raise(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Raise()
        expects (place < 50u)
        ensures (place == old(place) + 2u)
    {
        place = place + 2u;
    }
};

verified void may_throw(unsigned n)
    ensures (n <= 3u)
{
    if (n > 3u) {
        throw 1;
    }
}

verified unsigned bump(unsigned& place)
    expects (place < 100u)
    ensures (place == old(place) + 1u && result == place)
{
    ++place;
    return place;
}

verified unsigned false_unwinding_owes_the_destructor_its_precondition(unsigned n)
    ensures (true)
{
    unsigned x = 1u;
    try {
        Raise raise{x};
        x = 60u;
        may_throw(n);
        x = 5u;
    } catch (int) {
    }
    return x;
}

// A call that returns was within its limit; one that throws says nothing.
verified unsigned true_unwinding_has_the_precondition(unsigned n)
    ensures ((result == 7u || result == 42u) && (n <= 3u || result == 42u))
{
    unsigned x = 1u;
    try {
        Raise raise{x};
        x = 40u;
        may_throw(n);
        x = 5u;
    } catch (int) {
    }
    return x;
}

verified unsigned false_unwinding_skips_the_guard(unsigned n)
    ensures (result == (n <= 3u ? 7u : 40u))
{
    unsigned x = 1u;
    try {
        Raise raise{x};
        x = 40u;
        may_throw(n);
        x = 5u;
    } catch (int) {
    }
    return x;
}

verified unsigned false_destroyed_twice()
    ensures (result == 3u)
{
    unsigned x = 1u;
    {
        Raise raise{x};
        raise.~Raise();
    }
    return x;
}

verified unsigned true_bound_through_a_reference()
    ensures (result == 0u)
{
    unsigned x = 5u;
    unsigned& alias = x;
    {
        Reset reset{alias};
    }
    return x;
}

verified unsigned false_bound_to_a_copy()
    ensures (result == 5u)
{
    unsigned x = 5u;
    unsigned& alias = x;
    {
        Reset reset{alias};
    }
    return x;
}

verified unsigned true_value_parameter_is_read_first(unsigned n)
    ensures (result == n)
{
    Reset reset{n};
    return n;
}

verified unsigned true_value_parameter_is_reset(unsigned n)
    ensures (result == 0u)
{
    {
        Reset reset{n};
    }
    return n;
}

verified unsigned true_returned_call_runs_before_the_guard()
    ensures (result == 4u)
{
    unsigned x = 3u;
    Reset reset{x};
    return bump(x);
}

verified unsigned true_loop_under_a_guard(unsigned n)
    expects (n < 40u)
    ensures (result == n + 2u)
{
    unsigned x = 0u;
    {
        Raise raise{x};
        for (unsigned i = 0u; i < n; ++i)
            invariant (i <= n && x == i)
            decreases (n - i)
        {
            ++x;
        }
    }
    return x;
}

verified unsigned false_loop_under_a_guard_is_all(unsigned n)
    expects (n < 40u)
    ensures (result == n)
{
    unsigned x = 0u;
    {
        Raise raise{x};
        for (unsigned i = 0u; i < n; ++i)
            invariant (i <= n && x == i)
            decreases (n - i)
        {
            ++x;
        }
    }
    return x;
}

verified unsigned true_return_from_a_loop_runs_the_guard(unsigned n, unsigned& seen)
    expects (n < 40u)
    ensures (seen == 0u)
{
    seen = 1u;
    Reset reset{seen};
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 3u) {
            return i;
        }
        seen = i;
    }
    return n;
}

verified unsigned false_return_from_a_loop_skips_the_guard(unsigned n, unsigned& seen)
    expects (n > 5u && n < 40u)
    ensures (seen == 2u)
{
    seen = 1u;
    Reset reset{seen};
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 3u) {
            return i;
        }
        seen = i;
    }
    return n;
}

verified unsigned true_guard_of_a_for_statement(unsigned n)
    expects (n < 40u)
    ensures (result == 0u)
{
    unsigned x = 0u;
    for (Reset reset{x}; x < n;)
        invariant (x <= n)
        decreases (n - x)
    {
        ++x;
    }
    return x;
}

verified unsigned false_guard_of_a_for_statement_is_forgotten(unsigned n)
    expects (n < 40u)
    ensures (result == n)
{
    unsigned x = 0u;
    for (Reset reset{x}; x < n;)
        invariant (x <= n)
        decreases (n - x)
    {
        ++x;
    }
    return x;
}

verified unsigned true_later_guard_gives_the_earlier_its_precondition()
    ensures (result == 2u)
{
    unsigned x = 60u;
    {
        Raise raise{x};
        Reset reset{x};
    }
    return x;
}

verified unsigned false_later_guard_has_no_one_before_it()
    ensures (true)
{
    unsigned x = 60u;
    {
        Reset reset{x};
        Raise raise{x};
    }
    return x;
}

verified unsigned true_unwinding_runs_inner_guards_first(unsigned n)
    expects (n > 3u)
    ensures (result == 2u)
{
    unsigned x = 9u;
    try {
        Raise raise{x};
        {
            Reset reset{x};
            x = 30u;
            may_throw(n);
        }
    } catch (int) {
    }
    return x;
}

verified unsigned false_unwinding_runs_outer_guards_first(unsigned n)
    expects (n > 3u)
    ensures (result == 0u)
{
    unsigned x = 9u;
    try {
        Raise raise{x};
        {
            Reset reset{x};
            x = 30u;
            may_throw(n);
        }
    } catch (int) {
    }
    return x;
}

verified unsigned true_handler_writes_after_the_guard(unsigned n)
    ensures (result <= 1u && (n <= 3u || result == 1u))
{
    unsigned x = 9u;
    try {
        Reset reset{x};
        may_throw(n);
    } catch (int) {
        ++x;
    }
    return x;
}

verified unsigned false_handler_writes_before_the_guard(unsigned n)
    ensures (result == 0u)
{
    unsigned x = 9u;
    try {
        Reset reset{x};
        may_throw(n);
    } catch (int) {
        ++x;
    }
    return x;
}

verified unsigned true_throw_in_a_handler_passes_the_outer_guard(unsigned n)
    expects (n > 3u)
    ensures (result == 0u)
{
    unsigned x = 9u;
    try {
        Reset outer{x};
        try {
            may_throw(n);
        } catch (int) {
            x = 4u;
            throw 2u;
        }
    } catch (unsigned) {
    }
    return x;
}

verified unsigned false_throw_in_a_handler_keeps_its_write(unsigned n)
    expects (n > 3u)
    ensures (result == 4u)
{
    unsigned x = 9u;
    try {
        Reset outer{x};
        try {
            may_throw(n);
        } catch (int) {
            x = 4u;
            throw 2u;
        }
    } catch (unsigned) {
    }
    return x;
}
