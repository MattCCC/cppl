// SPEC: DECLCOVER-021
// `__restrict` promises the optimizer that no other name reaches the object.
// Nothing here proves it: a call that gives both parameters one object breaks
// the promise, and then the read below may come before the write.

verified unsigned false_restricted_parameter(unsigned* __restrict p, unsigned* q)
    expects (writable(p) && readable(q))
    ensures (true)
{
    *p = 1u;
    return *q;
}

verified unsigned false_restricted_reference(unsigned& __restrict p, const unsigned& q)
    ensures (result == q)
{
    p = 1u;
    return q;
}

using Restricted = unsigned* __restrict;

verified unsigned false_restricted_by_an_alias(Restricted p, unsigned* q)
    expects (writable(p) && readable(q))
    ensures (true)
{
    *p = 1u;
    return *q;
}

struct Cell {
    unsigned value = 0u;

    verified unsigned false_restricted_object(const unsigned& other) __restrict
        ensures (result == other)
    {
        value = 1u;
        return other;
    }
};
