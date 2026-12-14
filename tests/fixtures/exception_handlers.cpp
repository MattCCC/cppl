// SPEC: EXCEPT-001, EXCEPTCONCUR-007, EXCEPTCONCUR-008, EXCEPTCONCUR-009
// An exception thrown inside a `try` block goes to its handlers once every
// local the block declared is destroyed; the first whose type catches it runs
// with what was written before the exception, then what follows the `try`
// statement (Annex K.3). A handler naming another arithmetic type is passed,
// a rethrow throws the caught exception again, and a `continue` in a handler
// belongs to the loop around the `try` statement.
#include <cstdio>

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

verified unsigned caught(unsigned value)
    ensures (result == value)
{
    try {
        if (value > 8u) {
            throw value;
        }
    } catch (unsigned thrown) {
        return thrown;
    }
    return value;
}

verified unsigned matched(unsigned value)
    expects (value < 1000u)
    ensures (result == value + 1u)
{
    try {
        if (value > 8u) {
            throw value;
        }
    } catch (int) {
        return 0u;
    } catch (unsigned thrown) {
        return thrown + 1u;
    }
    return value + 1u;
}

verified unsigned recovered(unsigned value)
    ensures (result == value || result == 0u)
{
    unsigned total = 0u;
    unsigned step = 1u;
    try {
        step = 2u;
        total = throwing(value);
    } catch (...) {
        return step - 2u;
    }
    return total;
}

verified unsigned rethrown(unsigned value)
    ensures (result == value || result == 7u)
{
    try {
        try {
            if (value > 8u) {
                throw 5;
            }
        } catch (int code) {
            if (code == 5) {
                throw;
            }
            return 0u;
        }
    } catch (int code) {
        if (code == 5) {
            return 7u;
        }
        return 0u;
    }
    return value;
}

verified unsigned guarded(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    try {
        const unsigned got = throwing(value);
        lock.held = 0u;
        return got;
    } catch (...) {
        lock.held = 0u;
    }
    return value;
}

verified unsigned scoped(unsigned value)
    ensures (result == value)
{
    try {
        Lock lock{0u};
        return throwing(value);
    } catch (...) {
        return value;
    }
}

verified unsigned retried(unsigned value)
    ensures (result <= 8u)
{
    unsigned attempt = value;
    unsigned seen = 0u;
    for (unsigned round = 0u; round < 3u; ++round)
        invariant (round <= 3u)
        decreases (3u - round)
    {
        unsigned marker = 0u;
        try {
            for (unsigned step = 0u; step < 2u; ++step)
                invariant (step <= 2u && marker == 0u)
                decreases (2u - step)
            {
                seen = throwing(attempt);
            }
            return throwing(attempt);
        } catch (int) {
            marker = 1u;
            attempt = attempt / 2u;
            continue;
        }
    }
    return 0u;
}

verified unsigned paired_handled(unsigned value)
    ensures (result == value + value || result == 6u)
{
    unsigned kept = 5u;
    try {
        unsigned first = throwing(value), second = throwing(value);
        return first + second;
    } catch (...) {
        kept = kept + 1u;
        return kept;
    }
}

int main() {
    const unsigned sum = caught(3u) + caught(9u) + matched(4u) + matched(10u) + recovered(5u) + recovered(9u) +
                         rethrown(3u) + rethrown(9u) + guarded(2u) + guarded(10u) + scoped(1u) + scoped(12u) +
                         retried(40u) + retried(4u) + paired_handled(2u) + paired_handled(11u);
    std::printf("%u\n", sum);
    return 0;
}
