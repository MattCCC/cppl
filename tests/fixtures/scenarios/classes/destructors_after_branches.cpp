// SPEC: CLASS-005, CLASS-044
// A block that follows a branch is reached on more than one path. A local of
// it with a destructor is one local on each of them, and its destructor runs
// where that block ends on the path taken.

struct Zero {
    unsigned& place;

    verified explicit Zero(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Zero()
        ensures (place == 0u)
    {
        place = 0u;
    }
};

struct Three {
    unsigned& place;

    verified explicit Three(unsigned& p)
        ensures (true)
        : place(p)
    {}

    verified ~Three()
        ensures (place == old(place) + 3u)
    {
        place = place + 3u;
    }
};

struct Note {
    unsigned kept;

    verified explicit Note(unsigned k)
        ensures (true)
        : kept(k)
    {}

    verified ~Note()
        ensures (true)
    {}
};

verified unsigned true_block_after_a_branch(bool d)
    ensures (result == 0u)
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    {
        Zero zero{x};
        x = 5u;
    }
    return x;
}

verified unsigned false_block_after_a_branch_keeps_its_write(bool d)
    ensures (result == 5u)
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    {
        Zero zero{x};
        x = 5u;
    }
    return x;
}

verified unsigned true_block_after_a_branch_adds(bool d)
    ensures (result == (d ? 4u : 6u))
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    {
        Three three{x};
    }
    return x;
}

verified unsigned false_block_after_a_branch_adds_on_one_path(bool d)
    ensures (result == (d ? 1u : 6u))
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    {
        Three three{x};
    }
    return x;
}

verified unsigned true_guards_in_two_branches_in_a_row(bool c, bool d)
    ensures (result == (c ? 0u : 3u) + (d ? 7u : 4u))
{
    unsigned x = 3u;
    unsigned y = 4u;
    if (c) {
        Zero zero{x};
        x = 1u;
    }
    if (d) {
        Three three{y};
    }
    return x + y;
}

verified unsigned false_second_branch_guard_is_forgotten(bool c, bool d)
    ensures (result == (c ? 0u : 3u) + 4u)
{
    unsigned x = 3u;
    unsigned y = 4u;
    if (c) {
        Zero zero{x};
        x = 1u;
    }
    if (d) {
        Three three{y};
    }
    return x + y;
}

verified unsigned true_one_variable_guarded_twice_in_a_row(bool c, bool d)
    ensures (result == (c || d ? 0u : 9u))
{
    unsigned x = 9u;
    if (c) {
        Zero zero{x};
        x = 1u;
    }
    if (d) {
        Zero zero{x};
        Three three{x};
        x = 2u;
    }
    return x;
}

verified unsigned false_first_guard_runs_again(bool c, bool d)
    ensures (result == (c ? 0u : (d ? 3u : 9u)))
{
    unsigned x = 9u;
    if (c) {
        Zero zero{x};
        x = 1u;
    }
    if (d) {
        Zero zero{x};
        Three three{x};
        x = 2u;
    }
    return x;
}

verified unsigned true_guard_after_an_inner_branch(bool c, bool d)
    ensures (result == (c ? 0u : 3u))
{
    unsigned x = 3u;
    if (c) {
        if (d) {
            x = 1u;
        }
        {
            Zero zero{x};
            x = 5u;
        }
    }
    return x;
}

verified unsigned true_guard_at_the_end_of_the_body(bool d)
    ensures (result == (d ? 1u : 3u))
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    Zero zero{x};
    return x;
}

verified unsigned false_guard_at_the_end_runs_before_the_return(bool d)
    ensures (result == 0u)
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    Zero zero{x};
    return x;
}

verified unsigned true_guard_after_a_switch(unsigned k)
    ensures (result == (k == 1u ? 13u : 5u))
{
    unsigned x = 2u;
    switch (k) {
        case 1u:
            x = 10u;
            break;
        default:
            break;
    }
    {
        Three three{x};
    }
    return x;
}

verified unsigned true_guard_after_a_handler(bool fail)
    ensures (result == (fail ? 10u : 4u))
{
    unsigned x = 1u;
    try {
        if (fail) {
            throw 1;
        }
    } catch (int) {
        x = 7u;
    }
    {
        Three three{x};
    }
    return x;
}

verified unsigned false_guard_after_a_handler_runs_once_for_both(bool fail)
    ensures (result == 4u)
{
    unsigned x = 1u;
    try {
        if (fail) {
            throw 1;
        }
    } catch (int) {
        x = 7u;
    }
    {
        Three three{x};
    }
    return x;
}

verified unsigned true_throw_under_a_guard_after_a_branch(bool d, bool fail)
    ensures (result == (fail ? 1u : 0u))
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    try {
        Zero zero{x};
        if (fail) {
            throw 1;
        }
    } catch (int) {
        ++x;
    }
    return x;
}

verified unsigned false_throw_under_a_guard_after_a_branch_skips_it(bool d, bool fail)
    ensures (result == (fail ? (d ? 2u : 4u) : 0u))
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    try {
        Zero zero{x};
        if (fail) {
            throw 1;
        }
    } catch (int) {
        ++x;
    }
    return x;
}

verified unsigned true_plain_destructor_after_a_branch(bool d)
    ensures (result == 5u)
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    {
        Note note{x};
        x = 5u;
    }
    return x;
}

verified unsigned true_plain_destructors_in_two_branches_in_a_row(bool c, bool d)
    ensures (result == (d ? 2u : (c ? 1u : 3u)))
{
    unsigned x = 3u;
    if (c) {
        Note first{x};
        x = 1u;
    }
    if (d) {
        Note second{x};
        x = 2u;
    }
    return x;
}

verified unsigned false_plain_destructors_in_a_row_keep_the_first(bool c, bool d)
    ensures (result == (c ? 1u : (d ? 2u : 3u)))
{
    unsigned x = 3u;
    if (c) {
        Note first{x};
        x = 1u;
    }
    if (d) {
        Note second{x};
        x = 2u;
    }
    return x;
}

verified unsigned true_early_return_between_guarded_blocks(bool c, bool d, unsigned& seen)
    ensures (seen == (c ? 0u : 3u))
{
    seen = 9u;
    if (c) {
        Zero zero{seen};
        return 1u;
    }
    if (d) {
        seen = 2u;
    }
    {
        Three three{seen};
        seen = 0u;
    }
    return 2u;
}

verified unsigned false_early_return_reaches_the_later_guard(bool c, bool d, unsigned& seen)
    ensures (seen == 3u)
{
    seen = 9u;
    if (c) {
        Zero zero{seen};
        return 1u;
    }
    if (d) {
        seen = 2u;
    }
    {
        Three three{seen};
        seen = 0u;
    }
    return 2u;
}

// A block nested in the guard's own ends before the guard does: the guard is
// still there for the write that follows it.
verified unsigned true_nested_block_under_a_guard_after_a_branch(bool d)
    ensures (result == 0u)
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    {
        Zero zero{x};
        {
            x = 7u;
        }
        x = 5u;
    }
    return x;
}

verified unsigned false_nested_block_ends_the_guard_after_a_branch(bool d)
    ensures (result == 5u)
{
    unsigned x = 3u;
    if (d) {
        x = 1u;
    }
    {
        Zero zero{x};
        {
            x = 7u;
        }
        x = 5u;
    }
    return x;
}
