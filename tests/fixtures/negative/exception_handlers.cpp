// SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-008, EXCEPTCONCUR-009
// The nearest refusals of `exception_handlers.cpp`: a handler runs with what
// was written before the exception, never with what the statement that threw
// would have written; the first handler naming the thrown type catches it; a
// rethrow throws the value caught; a local of the `try` block is destroyed
// before the handler runs, and one outside it only where its scope ends. A
// handler reading what is not modeled, a call whose exception would enter a
// handler from a state nothing lowered, and a `throw` in an unsafe block in a
// `try` block are refused by name, and so are too many routes into handlers.
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned throwing(unsigned value)
    ensures (result == value && result <= 8u)
{
    if (value > 8u) {
        throw 2;
    }
    return value;
}

verified unsigned caught_wrong(unsigned value)
    ensures (result == value)
{
    try {
        if (value > 8u) {
            throw value;
        }
    } catch (unsigned thrown) {
        return thrown + 1u;
    }
    return value;
}

verified unsigned matched_first(unsigned value)
    expects (value < 1000u)
    ensures (result == value + 1u)
{
    try {
        if (value > 8u) {
            throw value;
        }
    } catch (unsigned) {
        return 0u;
    } catch (int) {
        return value + 1u;
    }
    return value + 1u;
}

verified unsigned recovered_written(unsigned value)
    ensures (result == value || result == 0u)
{
    unsigned total = 0u;
    try {
        total = throwing(value);
    } catch (...) {
        return total;
    }
    return total;
}

verified unsigned rethrown_value(unsigned value)
    ensures (result == value)
{
    try {
        try {
            if (value > 8u) {
                throw 5;
            }
        } catch (int) {
            throw;
        }
    } catch (int code) {
        if (code == 5) {
            return 0u;
        }
    }
    return value;
}

verified unsigned guarded_unreleased(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    try {
        const unsigned got = throwing(value);
        lock.held = 0u;
        return got;
    } catch (...) {
    }
    return value;
}

verified unsigned scoped_held(unsigned value)
    ensures (result == value)
{
    try {
        Lock lock{1u};
        const unsigned got = throwing(value);
        lock.held = 0u;
        return got;
    } catch (...) {
        return value;
    }
}

verified unsigned retried_unbounded(unsigned value)
    ensures (result <= 8u)
{
    unsigned attempt = value;
    for (unsigned round = 0u; round < 3u; ++round)
        invariant (round <= 3u)
        decreases (3u - round)
    {
        try {
            return throwing(attempt);
        } catch (int) {
            break;
        }
    }
    return attempt;
}

verified unsigned paired_spoiled(unsigned value)
    ensures (result == value + value || result == 6u)
{
    unsigned kept = 5u;
    try {
        unsigned first = throwing(value), second = throwing(value);
        return first + second;
    } catch (...) {
        kept = kept + 2u;
        return kept;
    }
}

verified unsigned by_value(unsigned value)
    ensures (result == value)
{
    try {
        if (value > 8u) {
            throw 1;
        }
    } catch (Lock) {
        return value;
    }
    return value;
}

verified unsigned read_reference(unsigned value)
    ensures (result == value)
{
    try {
        if (value > 8u) {
            throw value;
        }
    } catch (const unsigned& thrown) {
        return thrown;
    }
    return value;
}

verified unsigned conditioned(unsigned value)
    ensures (result == value)
{
    try {
        if (throwing(value) > 2u) {
            return value;
        }
    } catch (...) {
        return value;
    }
    return value;
}

verified unsigned unsafe_thrown(unsigned value)
    ensures (result == value)
{
    try {
        unsafe {
            if (value > 8u) {
                throw 5;
            }
        }
    } catch (int) {
        return value;
    }
    return value;
}

verified unsigned many_routes(unsigned value)
    ensures (result == value)
{
    unsigned total = value;
    try {
        if (value > 1u) {
            total = value;
        }
        if (value > 2u) {
            total = value;
        }
        if (value > 3u) {
            total = value;
        }
        if (value > 4u) {
            total = value;
        }
        if (value > 5u) {
            total = value;
        }
        if (value > 6u) {
            total = value;
        }
        if (value > 7u) {
            total = value;
        }
        total = throwing(total);
    } catch (...) {
        return value;
    }
    return total;
}

int main() {
    return static_cast<int>(caught_wrong(0u) + matched_first(0u) + recovered_written(0u) + rethrown_value(0u) +
                            guarded_unreleased(0u) + scoped_held(0u) + retried_unbounded(0u) + paired_spoiled(0u) +
                            by_value(0u) + read_reference(0u) + conditioned(0u) + unsafe_thrown(0u) + many_routes(0u));
}
