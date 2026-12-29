// SPEC: EXCEPT-001
// A handler takes an exception of its own type or of a class derived from it,
// and of no type that merely converts to it.

struct Error {
    unsigned code;
};

struct Severe : Error {
    unsigned level;
};

enum Kind { First, Second };

verified unsigned true_short_is_not_taken_as_int()
    ensures (result == 2u)
{
    const short s = 1;
    try {
        throw s;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned false_short_is_taken_as_int()
    ensures (result == 1u)
{
    const short s = 1;
    try {
        throw s;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned true_enumerator_is_not_taken_as_int()
    ensures (result == 2u)
{
    try {
        throw First;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned false_enumerator_is_taken_as_int()
    ensures (result == 1u)
{
    try {
        throw Second;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned true_character_is_not_taken_as_int()
    ensures (result == 2u)
{
    try {
        throw 'a';
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned true_truth_is_not_taken_as_int()
    ensures (result == 2u)
{
    try {
        throw true;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned false_truth_is_taken_as_int()
    ensures (result == 1u)
{
    try {
        throw true;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned true_wide_is_not_taken_as_int()
    ensures (result == 2u)
{
    try {
        throw 1L;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned true_constant_is_taken_as_its_type()
    ensures (result == 1u)
{
    const int k = 1;
    try {
        throw k;
    } catch (int) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned true_handler_of_a_constant_takes_a_variable()
    ensures (result == 1u)
{
    int k = 1;
    try {
        throw k;
    } catch (const int&) {
        return 1u;
    } catch (...) {
        return 2u;
    }
}

verified unsigned true_derived_handler_stands_first()
    ensures (result == 9u)
{
    try {
        throw Severe{{5u}, 9u};
    } catch (const Severe& severe) {
        return severe.level;
    } catch (const Error&) {
        return 0u;
    }
    return 1u;
}

verified unsigned false_base_handler_is_preferred()
    ensures (result == 0u)
{
    try {
        throw Severe{{5u}, 9u};
    } catch (const Severe& severe) {
        return severe.level;
    } catch (const Error&) {
        return 0u;
    }
    return 1u;
}

verified unsigned true_base_object_passes_the_derived_handler()
    ensures (result == 5u)
{
    try {
        throw Error{5u};
    } catch (const Severe&) {
        return 1u;
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned false_base_object_is_taken_by_the_derived_handler()
    ensures (result == 1u)
{
    try {
        throw Error{5u};
    } catch (const Severe&) {
        return 1u;
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned true_caught_inside_the_loop(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned caught = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && caught == i)
        decreases (n - i)
    {
        try {
            throw 1;
        } catch (int) {
            ++caught;
        }
    }
    return caught;
}

verified unsigned false_caught_inside_the_loop_ends_it(unsigned n)
    expects (0u < n && n < 100u)
    ensures (result == 1u)
{
    unsigned caught = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && caught == i)
        decreases (n - i)
    {
        try {
            throw 1;
        } catch (int) {
            ++caught;
        }
    }
    return caught;
}

verified void fails_when(bool fail)
    ensures (!fail)
{
    if (fail) {
        throw Error{3u};
    }
}

verified void passes_on(bool fail)
    ensures (!fail)
{
    fails_when(fail);
}

verified unsigned true_passes_through_a_caller(bool fail)
    ensures ((result == 1u || result == 2u) && (!fail || result == 2u))
{
    try {
        passes_on(fail);
        return 1u;
    } catch (const Error&) {
        return 2u;
    }
}

verified unsigned false_caller_in_between_ends_it(bool fail)
    ensures (result == 1u)
{
    try {
        passes_on(fail);
        return 1u;
    } catch (const Error&) {
        return 2u;
    }
}

verified unsigned true_catch_all_rethrows_the_same_object(unsigned n)
    ensures (result == n)
{
    try {
        try {
            throw Error{n};
        } catch (...) {
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return n + 1u;
}

verified unsigned false_catch_all_ends_it(unsigned n)
    ensures (result == n + 1u)
{
    try {
        try {
            throw Error{n};
        } catch (...) {
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return n + 1u;
}

verified unsigned true_throw_as_an_arm(unsigned n)
    ensures (result == (n > 3u ? 0u : n))
{
    try {
        return n > 3u ? throw 1 : n;
    } catch (int) {
        return 0u;
    }
}

verified unsigned false_throw_as_an_arm_gives_a_value(unsigned n)
    ensures (result == n)
{
    try {
        return n > 3u ? throw 1 : n;
    } catch (int) {
        return 0u;
    }
}

verified void false_rethrow_with_nothing_handled()
    ensures (true)
{
    throw;
}

verified void rethrows_for_its_caller()
    ensures (true)
{
    throw;
}

verified unsigned false_rethrow_in_a_callee_returns()
    ensures (result == 0u)
{
    try {
        try {
            throw Error{4u};
        } catch (const Error&) {
            rethrows_for_its_caller();
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned true_function_body_is_the_try(bool fail)
    ensures (result == (fail ? 2u : 1u)) try {
    if (fail) {
        throw 1;
    }
    return 1u;
} catch (int) {
    return 2u;
}

// A base reached through a virtual base is a base all the same: its handler
// takes the object, so nothing may rest on the handler being passed.
struct Root {
    unsigned code;
};

struct Shared : virtual Root {};

struct Leaf : Shared {};

verified unsigned true_handler_of_a_virtual_base_may_run(bool fail, const Leaf& object)
    ensures (result == 1u || result == 2u)
{
    try {
        if (fail) {
            throw object;
        }
    } catch (const Root&) {
        return 2u;
    }
    return 1u;
}

verified unsigned false_handler_of_a_virtual_base_is_passed(bool fail, const Leaf& object)
    ensures (result == 1u)
{
    try {
        if (fail) {
            throw object;
        }
    } catch (const Root&) {
        return 2u;
    }
    return 1u;
}
