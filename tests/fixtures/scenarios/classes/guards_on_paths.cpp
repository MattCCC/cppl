// SPEC: CLASS-044, CLASS-020, EXCEPT-001
// Guards on every way out of a block: the later one runs first, a returned
// value is read before any of them runs, and one not yet declared does not run.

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

struct Twice {
    unsigned& place;

    verified explicit Twice(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Twice()
        expects (place < 50u)
        ensures (place == old(place) * 2u)
    {
        place = place * 2u;
    }
};

struct Lower {
    bool& place;

    verified explicit Lower(bool& p)
        ensures (true)
        : place(p)
    {}

    verified ~Lower()
        ensures (!place)
    {
        place = false;
    }
};

verified void set_to(unsigned& place, unsigned value)
    ensures (place == value)
{
    place = value;
}

verified unsigned true_later_guard_runs_first()
    ensures (result == 8u)
{
    unsigned x = 3u;
    {
        Raise raise{x};
        Twice twice{x};
    }
    return x;
}

verified unsigned false_earlier_guard_runs_first()
    ensures (result == 10u)
{
    unsigned x = 3u;
    {
        Raise raise{x};
        Twice twice{x};
    }
    return x;
}

verified unsigned true_return_reads_before_the_guard_runs()
    ensures (result == 3u)
{
    unsigned x = 3u;
    Reset reset{x};
    return x;
}

verified unsigned false_return_reads_after_the_guard_ran()
    ensures (result == 0u)
{
    unsigned x = 3u;
    Reset reset{x};
    return x;
}

verified void true_parameter_is_reset(unsigned& n)
    ensures (n == 0u)
{
    Reset reset{n};
    n = 9u;
}

verified void false_parameter_keeps_the_last_write(unsigned& n)
    ensures (n == 9u)
{
    Reset reset{n};
    n = 9u;
}

verified unsigned true_guard_of_one_branch(bool on)
    ensures (result == (on ? 0u : 5u))
{
    unsigned x = 5u;
    if (on) {
        Reset reset{x};
    }
    return x;
}

verified unsigned false_guard_of_one_branch_runs_on_both(bool on)
    ensures (result == 0u)
{
    unsigned x = 5u;
    if (on) {
        Reset reset{x};
    }
    return x;
}

verified unsigned true_early_return_runs_the_guard(bool early, unsigned& seen)
    ensures (seen == 0u)
{
    seen = 4u;
    Reset reset{seen};
    if (early) {
        return 1u;
    }
    seen = 7u;
    return 2u;
}

verified unsigned true_handler_sees_what_the_guard_left()
    ensures (result == 0u)
{
    unsigned x = 6u;
    try {
        Reset reset{x};
        throw 1;
    } catch (int) {
        return x;
    }
    return 99u;
}

verified unsigned false_handler_sees_the_value_at_the_throw()
    ensures (result == 6u)
{
    unsigned x = 6u;
    try {
        Reset reset{x};
        throw 1;
    } catch (int) {
        return x;
    }
    return 99u;
}

verified unsigned true_guard_not_yet_declared_does_not_run(bool fail)
    ensures (result == (fail ? 6u : 0u))
{
    unsigned x = 6u;
    try {
        if (fail) {
            throw 1;
        }
        Reset reset{x};
    } catch (int) {
    }
    return x;
}

verified unsigned false_guard_not_yet_declared_runs(bool fail)
    ensures (result == 0u)
{
    unsigned x = 6u;
    try {
        if (fail) {
            throw 1;
        }
        Reset reset{x};
    } catch (int) {
    }
    return x;
}

verified unsigned false_destructor_is_owed_its_precondition()
    ensures (true)
{
    unsigned x = 1u;
    {
        Raise raise{x};
        x = 60u;
    }
    return x;
}

verified unsigned true_destructor_has_its_precondition()
    ensures (result == 42u)
{
    unsigned x = 1u;
    {
        Raise raise{x};
        x = 40u;
    }
    return x;
}

verified unsigned true_inner_block_ends_first()
    ensures (result == 2u)
{
    unsigned x = 9u;
    {
        Raise outer{x};
        {
            Reset inner{x};
            x = 30u;
        }
    }
    return x;
}

verified unsigned false_outer_block_ends_first()
    ensures (result == 0u)
{
    unsigned x = 9u;
    {
        Raise outer{x};
        {
            Reset inner{x};
            x = 30u;
        }
    }
    return x;
}

verified unsigned true_call_writes_what_the_guard_raises()
    ensures (result == 12u)
{
    unsigned x = 1u;
    {
        Raise raise{x};
        set_to(x, 10u);
    }
    return x;
}

verified unsigned false_call_under_a_guard_is_forgotten()
    ensures (result == 3u)
{
    unsigned x = 1u;
    {
        Raise raise{x};
        set_to(x, 10u);
    }
    return x;
}

verified unsigned true_break_out_of_a_case_runs_the_guard(unsigned k)
    ensures (result == (k == 1u ? 0u : 5u))
{
    unsigned x = 5u;
    switch (k) {
        case 1u: {
            Reset reset{x};
            break;
        }
        default:
            break;
    }
    return x;
}

verified unsigned true_returned_sum_is_read_first()
    ensures (result == 7u)
{
    unsigned x = 3u;
    unsigned y = 4u;
    Reset first{x};
    Reset second{y};
    return x + y;
}

verified unsigned true_initializer_guard_lives_through_both_branches(bool on)
    ensures (result == 0u)
{
    unsigned x = 5u;
    if (Reset reset{x}; on) {
        x = 6u;
    } else {
        x = 7u;
    }
    return x;
}

verified unsigned false_initializer_guard_ends_before_the_branches(bool on)
    ensures (result == 6u || result == 7u)
{
    unsigned x = 5u;
    if (Reset reset{x}; on) {
        x = 6u;
    } else {
        x = 7u;
    }
    return x;
}

verified bool true_flag_is_lowered()
    ensures (!result)
{
    bool busy = true;
    {
        Lower lower{busy};
    }
    return busy;
}

verified bool false_flag_stays_raised()
    ensures (result)
{
    bool busy = true;
    {
        Lower lower{busy};
    }
    return busy;
}

verified unsigned true_rethrow_passes_the_outer_guard()
    ensures (result == 0u)
{
    unsigned x = 6u;
    try {
        Reset outer{x};
        try {
            throw 1;
        } catch (int) {
            x = 8u;
            throw;
        }
    } catch (int) {
    }
    return x;
}

verified unsigned false_rethrow_keeps_the_handlers_write()
    ensures (result == 8u)
{
    unsigned x = 6u;
    try {
        Reset outer{x};
        try {
            throw 1;
        } catch (int) {
            x = 8u;
            throw;
        }
    } catch (int) {
    }
    return x;
}
