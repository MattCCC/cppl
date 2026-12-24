// `decreases` promises an end: the measure falls at every turn and every call
// that comes back to the function, and never below its floor. One that rises,
// stays or wraps promises nothing.
//
// SPEC: TERMINATION-004, TERMINATION-005, TERMINATION-006, TERMINATION-007, LOOP-006

namespace measures {

verified unsigned true_falls_by_one(unsigned n)
    ensures (result == 0u)
    decreases (n)
{
    while (n > 0u)
        invariant (n >= 0u)
        decreases (n)
    {
        --n;
    }
    return n;
}

verified unsigned false_stays(unsigned n)
    ensures (result == 0u)
{
    while (n > 0u)
        invariant (n >= 0u)
        decreases (n)
    {
        if (n > 5u) {
            --n;
        }
    }
    return n;
}

verified unsigned false_rises(unsigned n)
    expects (n < 100u)
    ensures (result == 100u)
{
    while (n < 100u)
        invariant (n <= 100u)
        decreases (n)
    {
        ++n;
    }
    return n;
}

verified unsigned true_falls_to_the_bound(unsigned n)
    expects (n < 100u)
    ensures (result == 100u)
{
    while (n < 100u)
        invariant (n <= 100u)
        decreases (100u - n)
    {
        ++n;
    }
    return n;
}

// Halving ends, and so does stepping down by two from any number.
verified unsigned true_halves(unsigned n)
    ensures (result == 0u)
{
    while (n > 0u)
        invariant (n >= 0u)
        decreases (n)
    {
        n /= 2u;
    }
    return n;
}

verified unsigned false_steps_over_zero(unsigned n)
    ensures (result == 0u)
{
    while (n != 0u)
        invariant (n >= 0u)
        decreases (n)
    {
        n -= 2u;
    }
    return n;
}

// Two parts: the first falls, or it stays and the second falls.
verified unsigned true_two_counters(unsigned a, unsigned b)
    expects (a < 100u && b < 100u)
    ensures (result == 0u)
{
    while (a > 0u || b > 0u)
        invariant (a < 100u && b < 100u)
        decreases (a, b)
    {
        if (b > 0u) {
            --b;
        } else {
            --a;
            b = 99u;
        }
    }
    return a + b;
}

verified unsigned false_second_part_alone(unsigned a, unsigned b)
    expects (a < 100u && b < 100u)
    ensures (result == 0u)
{
    while (a > 0u || b > 0u)
        invariant (a < 100u && b < 100u)
        decreases (b, a)
    {
        if (b > 0u) {
            --b;
        } else {
            --a;
            b = 99u;
        }
    }
    return a + b;
}

verified unsigned true_recursion_falls(unsigned n)
    ensures (result == n)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return true_recursion_falls(n - 1u) + 1u;
}

verified unsigned false_recursion_stays(unsigned n)
    ensures (result == n)
    decreases (n)
{
    if (n == 0u) {
        return 0u;
    }
    return false_recursion_stays(n);
}

// `continue` ends a turn too.
verified unsigned false_continue_without_a_step(unsigned n)
    ensures (result == 0u)
{
    while (n > 0u)
        invariant (n >= 0u)
        decreases (n)
    {
        if (n == 7u) {
            continue;
        }
        --n;
    }
    return n;
}

} // namespace measures
