// Which handler takes an exception is decided by its type, in the order the
// handlers stand; what follows the `try` runs after any of them that ends; and
// what a function wrote before it threw stays written.
//
// SPEC: EXCEPTCONCUR-001, EXCEPTCONCUR-007, EXCEPTCONCUR-008, EXCEPTCONCUR-009

namespace handlers {

struct Error {
    unsigned code;
};
struct Severe : Error {
    unsigned level;
};

verified unsigned true_takes_its_type(bool fail)
    ensures (result == (fail ? 1u : 0u))
{
    try {
        if (fail) {
            throw 5u;
        }
    } catch (int) {
        return 2u;
    } catch (unsigned) {
        return 1u;
    }
    return 0u;
}

// No conversion between integer types: `int` is not `unsigned`.
verified unsigned false_converts_to_the_first_handler(bool fail)
    expects (fail)
    ensures (result == 2u)
{
    try {
        if (fail) {
            throw 5u;
        }
    } catch (int) {
        return 2u;
    } catch (unsigned) {
        return 1u;
    }
    return 0u;
}

verified unsigned true_reads_what_was_thrown(unsigned n)
    expects (n < 100u)
    ensures (result == n + 1u)
{
    try {
        throw Error{n};
    } catch (const Error& error) {
        return error.code + 1u;
    }
    return 0u;
}

// The handler of a base takes an object of a derived class, standing first.
verified unsigned true_base_handler_first(unsigned n)
    ensures (result == 1u)
{
    try {
        throw Severe{{n}, 3u};
    } catch (const Error&) {
        return 1u;
    } catch (...) {
        return 2u;
    }
    return 0u;
}

verified unsigned true_any_handler_last(unsigned n)
    ensures (result == 2u)
{
    try {
        throw n;
    } catch (const Error&) {
        return 1u;
    } catch (...) {
        return 2u;
    }
    return 0u;
}

verified unsigned true_goes_on_behind_the_handler(bool fail)
    ensures (result == (fail ? 11u : 10u))
{
    unsigned value = 0u;
    try {
        if (fail) {
            throw 1u;
        }
    } catch (unsigned one) {
        value = one;
    }
    return value + 10u;
}

verified unsigned true_write_before_the_throw_stays()
    ensures (result == 7u)
{
    unsigned value = 0u;
    try {
        value = 7u;
        throw 1;
    } catch (int) {
    }
    return value;
}

verified unsigned false_write_before_the_throw_is_undone()
    ensures (result == 0u)
{
    unsigned value = 0u;
    try {
        value = 7u;
        throw 1;
    } catch (int) {
    }
    return value;
}

verified unsigned false_write_behind_the_throw_happens(bool fail)
    ensures (result == 7u)
{
    unsigned value = 0u;
    try {
        if (fail) {
            throw 1;
        }
        value = 7u;
    } catch (int) {
    }
    return value;
}

// Thrown again, the outer handler takes it.
verified unsigned true_thrown_again()
    ensures (result == 12u)
{
    unsigned value = 0u;
    try {
        try {
            throw 5u;
        } catch (unsigned) {
            value = 10u;
            throw;
        }
    } catch (unsigned n) {
        value += n - 3u;
    }
    return value;
}

// One thrown inside a handler is not taken by the handlers beside it.
verified unsigned true_thrown_in_a_handler()
    ensures (result == 3u)
{
    try {
        try {
            throw 1u;
        } catch (unsigned) {
            throw 2;
        } catch (int) {
            return 1u;
        }
    } catch (int) {
        return 3u;
    }
    return 0u;
}

verified unsigned false_handler_beside_takes_it()
    ensures (result == 1u)
{
    try {
        try {
            throw 1u;
        } catch (unsigned) {
            throw 2;
        } catch (int) {
            return 1u;
        }
    } catch (int) {
        return 3u;
    }
    return 0u;
}

// A handler that takes a copy writes the copy, one that takes a reference the
// exception itself, which a second handler sees.
verified unsigned true_reference_changes_the_exception()
    ensures (result == 8u)
{
    try {
        try {
            throw Error{1u};
        } catch (Error& error) {
            error.code = 8u;
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

verified unsigned false_copy_changes_the_exception()
    ensures (result == 8u)
{
    try {
        try {
            throw Error{1u};
        } catch (Error error) {
            error.code = 8u;
            throw;
        }
    } catch (const Error& error) {
        return error.code;
    }
    return 0u;
}

// Declared not to throw, it may not let one out.
verified unsigned false_lets_one_out(bool fail) noexcept
    ensures (result == 0u)
{
    if (fail) {
        throw 1;
    }
    return 0u;
}

} // namespace handlers
