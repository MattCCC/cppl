// SPEC: STORAGE-013, STORAGE-012
// What a pointer's object held on entry and what it holds now, after writes
// that may or may not reach it.

verified void raised(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 1u)
{
    ++*p;
}

verified void true_conditional_write(unsigned* p, bool on)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == (on ? 0u : old(*p)))
{
    if (on) {
        *p = 0u;
    }
}

verified void false_conditional_write_on_both_paths(unsigned* p, bool on)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == 0u)
{
    if (on) {
        *p = 0u;
    }
}

verified void true_written_and_restored(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p))
{
    const unsigned kept = *p;
    *p = 7u;
    *p = kept;
}

verified void false_written_and_left(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p))
{
    *p = 7u;
}

verified void true_last_write_stands(unsigned* p, unsigned* q)
    expects (writable(p) && writable(q))
    expects (readable(p) && readable(q))
    ensures (*q == 2u)
{
    *p = 1u;
    *q = 2u;
}

verified void false_first_write_stands(unsigned* p, unsigned* q)
    expects (writable(p) && writable(q))
    expects (readable(p) && readable(q))
    ensures (*p == 1u)
{
    *p = 1u;
    *q = 2u;
}

verified void false_other_object_is_untouched(unsigned* p, unsigned* q)
    expects (writable(p) && writable(q))
    expects (readable(p) && readable(q))
    ensures (*q == old(*q))
{
    *p = 1u;
}

verified void true_counted_through_the_pointer(unsigned* p, unsigned n)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == n)
{
    *p = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && *p == i)
        decreases (n - i)
    {
        ++*p;
    }
}

verified void false_counted_one_more(unsigned* p, unsigned n)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == n + 1u)
{
    *p = 0u;
    for (unsigned i = 0u; i < n; ++i)
        invariant (i <= n && *p == i)
        decreases (n - i)
    {
        ++*p;
    }
}

verified void true_raised_twice(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 2u)
{
    raised(p);
    raised(p);
}

verified void false_raised_twice_counts_once(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 1u)
{
    raised(p);
    raised(p);
}

verified unsigned true_reference_written_last(unsigned* p, unsigned& r)
    expects (writable(p))
    expects (readable(p))
    ensures (result == 5u)
{
    *p = 4u;
    r = 5u;
    return r;
}

verified unsigned false_pointee_outlives_a_reference_write(unsigned* p, unsigned& r)
    expects (writable(p))
    expects (readable(p))
    ensures (result == 4u)
{
    *p = 4u;
    r = 5u;
    return *p;
}

verified unsigned true_local_is_written_through_its_address()
    ensures (result == 2u)
{
    unsigned x = 1u;
    unsigned* p = &x;
    *p = 2u;
    return x;
}

verified unsigned false_local_ignores_its_address()
    ensures (result == 1u)
{
    unsigned x = 1u;
    unsigned* p = &x;
    *p = 2u;
    return x;
}

verified unsigned false_null_is_read()
    ensures (true)
{
    unsigned* p = nullptr;
    return *p;
}

verified unsigned false_ended_local_is_read()
    ensures (true)
{
    unsigned* p = nullptr;
    {
        unsigned x = 1u;
        p = &x;
    }
    return *p;
}
