// SPEC: CONTRACT-012, CLASS-005, STMT-008
// A local's destructor runs at every exit from its block, and only there: a
// `break` out of a block nested in a loop body, a declaration a switch body
// holds without braces of its own, a `continue` of a do-while, a `return`
// from a switch inside a loop, and the end of a block an inner loop's
// `continue` or `break`, or a switch's `break`, does not leave. Each function
// leaves a lock held where one of those runs the destructor, so each is
// refused; the accepted twin, which releases the lock first, is
// `fixtures/objects_adversarial.cpp`.
struct Lock {
    unsigned held;

    verified ~Lock()
        expects (held == 0u)
    {}
};

verified unsigned nested_break(unsigned count)
    ensures (result <= count)
{
    unsigned total = 0u;
    while (total < count)
        invariant (total <= count)
        decreases (count - total)
    {
        {
            Lock lock{1u};
            if (total == 1u) {
                break;
            }
            lock.held = 0u;
        }
        total = total + 1u;
    }
    return total;
}

verified unsigned switch_body(unsigned value)
    ensures (result == value)
{
    switch (value) {
        default:
            Lock lock{1u};
            break;
    }
    return value;
}

verified unsigned case_body(unsigned value)
    ensures (result == value)
{
    switch (value)
    case 1u:
        Lock lock{1u};
    return value;
}

verified unsigned do_continue(unsigned count)
    expects (count < 10u)
    ensures (result >= 1u)
{
    unsigned total = 0u;
    do
        invariant (total <= 10u)
        decreases (10u - total)
    {
        total = total + 1u;
        Lock lock{1u};
        if (total < count) {
            continue;
        }
        lock.held = 0u;
    } while (total < count);
    return total;
}

verified unsigned switch_in_loop(unsigned count)
    ensures (result <= count)
{
    unsigned total = 0u;
    while (total < count)
        invariant (total <= count)
        decreases (count - total)
    {
        Lock lock{1u};
        switch (total) {
            case 1u:
                return total;
            default:
                break;
        }
        lock.held = 0u;
        total = total + 1u;
    }
    return total;
}

verified unsigned inner_continue(unsigned n)
    expects (n < 5u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        Lock lock{0u};
        unsigned j = 0u;
        while (j < 2u)
            invariant (j <= 2u)
            decreases (2u - j)
        {
            j = j + 1u;
            continue;
        }
        lock.held = 1u;
        i = i + 1u;
    }
    return i;
}

verified unsigned inner_break(unsigned n)
    expects (n < 5u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        Lock lock{0u};
        for (unsigned j = 0u; j < 2u; j = j + 1u)
            invariant (j <= 2u)
            decreases (2u - j)
        {
            break;
        }
        lock.held = 1u;
        i = i + 1u;
    }
    return i;
}

verified unsigned switch_break(unsigned value)
    ensures (result == value)
{
    {
        Lock lock{0u};
        switch (value) {
            case 0u:
                break;
            default:
                break;
        }
        lock.held = 1u;
    }
    return value;
}

verified unsigned inner_block_continue(unsigned n)
    expects (n < 5u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        Lock outer{0u};
        i = i + 1u;
        {
            Lock inner{0u};
            if (i < n) {
                continue;
            }
        }
        outer.held = 1u;
    }
    return i;
}

int main() {
    return 0;
}
