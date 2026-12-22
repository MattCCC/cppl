// An overload pair, the twin of loop_counted.cpp. Both share one qualified
// name; only the second's loop states a measure. Evidence is tied to each
// definition by its identity (USR), never by its name, so the second stays
// covered and the first, written before it, is refused (SPEC.md MEM-060).
verified unsigned count(unsigned n, unsigned from)
    ensures (result >= n)
{
    unsigned i = from;
    while (i < n) {
        i = i + 1u;
    }
    return i;
}

verified unsigned count(unsigned n)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    return i;
}
