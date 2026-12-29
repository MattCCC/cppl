// SPEC: EXCEPT-001
// The object an exception carries: which handler takes it, what a handler
// writes to it, what a rethrow passes on, and what `throw` copies.

struct Error {
    unsigned code;
};

struct Severe : Error {
    unsigned level;
};

verified unsigned true_nearest_handler_takes_it()
    ensures (result == 1u)
{
    try {
        try {
            throw Error{4u};
        } catch (const Error&) {
            return 1u;
        }
    } catch (...) {
        return 2u;
    }
    return 3u;
}

verified unsigned true_handler_of_another_type_is_passed()
    ensures (result == 2u)
{
    try {
        try {
            throw Error{4u};
        } catch (int) {
            return 1u;
        }
    } catch (const Error&) {
        return 2u;
    }
    return 3u;
}

verified unsigned false_handler_of_another_type_takes_it()
    ensures (result == 1u)
{
    try {
        try {
            throw Error{4u};
        } catch (int) {
            return 1u;
        }
    } catch (const Error&) {
        return 2u;
    }
    return 3u;
}

verified unsigned true_rethrown_object_keeps_its_value(unsigned n)
    ensures (result == n)
{
    try {
        try {
            throw Error{n};
        } catch (const Error&) {
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return n + 1u;
}

verified unsigned false_rethrown_object_is_another(unsigned n)
    ensures (result == n + 1u)
{
    try {
        try {
            throw Error{n};
        } catch (const Error&) {
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return n + 1u;
}

verified unsigned true_throw_in_a_handler_replaces_the_object(unsigned n)
    ensures (result == 7u)
{
    try {
        try {
            throw Error{n};
        } catch (const Error&) {
            throw Error{7u};
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned false_throw_in_a_handler_keeps_the_first_object(unsigned n)
    ensures (result == n)
{
    try {
        try {
            throw Error{n};
        } catch (const Error&) {
            throw Error{7u};
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned true_derived_object_is_read_as_its_base()
    ensures (result == 5u)
{
    try {
        throw Severe{{5u}, 9u};
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned false_base_handler_reads_the_derived_part()
    ensures (result == 9u)
{
    try {
        throw Severe{{5u}, 9u};
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned true_handlers_are_skipped_without_a_throw(bool fail)
    ensures (result == (fail ? 2u : 1u))
{
    unsigned r = 0u;
    try {
        if (fail) {
            throw 1;
        }
        r = 1u;
    } catch (int) {
        r = 2u;
    }
    return r;
}

verified unsigned false_handler_runs_either_way(bool fail)
    ensures (result == 2u)
{
    unsigned r = 0u;
    try {
        if (fail) {
            throw 1;
        }
        r = 1u;
    } catch (int) {
        r = 2u;
    }
    return r;
}

verified unsigned true_writes_before_the_throw_stay(bool fail)
    ensures (result == (fail ? 5u : 6u))
{
    unsigned r = 0u;
    try {
        r = 5u;
        if (fail) {
            throw 1;
        }
        r = 6u;
    } catch (int) {
    }
    return r;
}

verified unsigned false_writes_after_the_throw_happen(bool fail)
    ensures (result == 6u)
{
    unsigned r = 0u;
    try {
        r = 5u;
        if (fail) {
            throw 1;
        }
        r = 6u;
    } catch (int) {
    }
    return r;
}

verified void fails_above(unsigned n, unsigned limit)
    ensures (n <= limit)
{
    if (n > limit) {
        throw Error{n};
    }
}

verified unsigned true_returning_call_was_within(unsigned n)
    ensures (result <= 3u)
{
    try {
        fails_above(n, 3u);
        return n;
    } catch (const Error&) {
        return 0u;
    }
}

verified unsigned false_throwing_call_is_ignored(unsigned n)
    ensures (result == n)
{
    try {
        fails_above(n, 3u);
        return n;
    } catch (const Error&) {
        return 0u;
    }
}

verified unsigned true_throw_leaves_the_loop()
    ensures (result == 3u)
{
    unsigned i = 0u;
    try {
        while (true)
            invariant (i <= 3u)
            decreases (3u - i)
        {
            if (i == 3u) {
                throw 1;
            }
            ++i;
        }
    } catch (int) {
    }
    return i;
}

verified unsigned true_handler_writes_to_the_object_it_rethrows()
    ensures (result == 8u)
{
    try {
        try {
            throw Error{4u};
        } catch (Error& error) {
            error.code = 8u;
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned false_rethrow_restores_the_object()
    ensures (result == 4u)
{
    try {
        try {
            throw Error{4u};
        } catch (Error& error) {
            error.code = 8u;
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned true_throw_copies_its_operand()
    ensures (result == 4u)
{
    Error local{4u};
    try {
        throw local;
    } catch (Error& error) {
        local.code = 9u;
        return error.code;
    }
    return 0u;
}

verified unsigned false_handler_writes_to_the_operand()
    ensures (result == 9u)
{
    Error local{4u};
    try {
        throw local;
    } catch (Error& error) {
        error.code = 9u;
    }
    return local.code;
}

verified unsigned true_operand_is_kept_apart()
    ensures (result == 4u)
{
    Error local{4u};
    try {
        throw local;
    } catch (Error& error) {
        error.code = 9u;
    }
    return local.code;
}

verified unsigned true_second_try_starts_clean()
    ensures (result == 3u)
{
    unsigned r = 0u;
    try {
        throw Error{1u};
    } catch (const Error& error) {
        r += error.code;
    }
    try {
        throw Error{2u};
    } catch (const Error& error) {
        r += error.code;
    }
    return r;
}
