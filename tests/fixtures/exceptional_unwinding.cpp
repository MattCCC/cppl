// SPEC: CLASS-005, EXCEPT-001, EXCEPTCONCUR-001
// An exception leaving the scope of a local whose destructor is verified runs
// that destructor as it goes, the latest declared first, and each run owes the
// destructor's precondition at the values its object then holds (Annex K.2).
// A call that may end by an exception has that exceptional continuation; one
// shown not to, or declared not to, has none.
#include <cstdio>
#include <stdexcept>

struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

struct Count {
    unsigned left;

    verified ~Count()
        expects (left <= 5u)
    {}
};

verified unsigned throwing(unsigned value)
    ensures (result == value)
{
    if (value > 8u) {
        throw 2;
    }
    return value;
}

verified unsigned safe(unsigned value)
    ensures (result == value)
{
    return value;
}

verified unsigned thrown(unsigned value)
    ensures (result == 0u)
{
    Lock lock{1u};
    lock.held = 0u;
    if (value != 0u) {
        throw 1;
    }
    return 0u;
}

verified unsigned thrown_standard(unsigned value)
    ensures (result == 0u)
{
    Lock lock{0u};
    if (value != 0u) {
        throw std::runtime_error("nonzero");
    }
    return 0u;
}

verified unsigned released(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    lock.held = 0u;
    const unsigned copied = throwing(value);
    return copied;
}

verified unsigned held_across_safe(unsigned value)
    ensures (result == value)
{
    Lock lock{1u};
    const unsigned copied = safe(value);
    lock.held = 0u;
    return copied;
}

verified unsigned nested(unsigned value)
    ensures (result == value)
{
    Lock outer{0u};
    {
        Count inner{3u};
        const unsigned copied = throwing(value);
        inner.left = copied % 4u;
    }
    return throwing(value);
}

verified unsigned looped(unsigned value)
    ensures (result <= 24u)
{
    Lock lock{0u};
    unsigned total = 0u;
    for (unsigned i = 0u; i < 3u; ++i)
        invariant (i <= 3u && total <= i * 8u)
    {
        total = total + throwing(i % 8u);
    }
    return total;
}

verified unsigned paired(unsigned value)
    ensures (result == value)
{
    Lock first{0u}, second{throwing(value) * 0u};
    return value;
}

int main() {
    unsigned caught = 0u;
    try {
        static_cast<void>(thrown(1u));
    } catch (int) {
        caught = caught + 1u;
    }
    try {
        static_cast<void>(released(9u));
    } catch (int) {
        caught = caught + 1u;
    }
    const unsigned sum =
        thrown(0u) + thrown_standard(0u) + released(2u) + held_across_safe(3u) + nested(4u) + looped(5u) + paired(6u);
    std::printf("%u %u\n", sum, caught);
    return 0;
}
