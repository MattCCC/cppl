// SPEC: EXCEPT-001, EXCEPTCONCUR-004, CLASS-020
// Destructors run while an exception passes, and code behind a `throw` never
// does.

struct Counted {
    unsigned value = 0u;

    verified ~Counted()
        ensures (true)
    {
        value = 0u;
    }
};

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

verified unsigned true_code_behind_the_throw()
    ensures (result == 4u)
{
    unsigned x = 4u;
    try {
        throw 5;
        x = 9u;
    } catch (...) {
    }
    return x;
}

verified unsigned true_guard_runs_on_the_way_out()
    ensures (result == 0u)
{
    unsigned x = 1u;
    try {
        const Reset guard(x);
        throw 5;
    } catch (...) {
    }
    return x;
}

verified unsigned false_guard_does_not_run()
    ensures (result == 1u)
{
    unsigned x = 1u;
    try {
        const Reset guard(x);
        throw 5;
    } catch (...) {
    }
    return x;
}

verified unsigned true_guard_runs_at_the_end_of_the_block()
    ensures (result == 0u)
{
    unsigned x = 1u;
    {
        const Reset guard(x);
        x = 7u;
    }
    return x;
}

// The value returned is taken before the locals are destroyed.
verified unsigned true_result_is_taken_first()
    ensures (result == 1u)
{
    unsigned x = 1u;
    const Reset guard(x);
    return x;
}
