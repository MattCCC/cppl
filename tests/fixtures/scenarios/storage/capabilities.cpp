// SPEC: DEFINEDBEHAVIOR-006, DEFINEDBEHAVIOR-008
// What a pointer may be used for is stated and never guessed.

verified unsigned false_read_without_a_capability(const unsigned* p)
    ensures (true)
{
    return *p;
}

verified unsigned false_not_null_is_not_enough(const unsigned* p)
    expects (p != nullptr)
    ensures (true)
{
    return *p;
}

verified unsigned true_read(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return *p;
}

verified void false_write_with_a_read_capability(unsigned* p)
    expects (readable(p))
    ensures (true)
{
    *p = 1u;
}

verified unsigned true_written_then_read(unsigned* p)
    expects (writable(p) && readable(p))
    ensures (result == 1u)
{
    *p = 1u;
    return *p;
}

verified unsigned false_read_past_the_extent(const unsigned* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    return p[n];
}

verified unsigned true_read_within_the_extent(const unsigned* p, unsigned n)
    expects (readable(p, n) && n > 0u)
    ensures (true)
{
    return p[n - 1u];
}

verified unsigned false_read_of_an_empty_extent(const unsigned* p, unsigned n)
    expects (readable(p, n))
    ensures (true)
{
    return p[0u];
}

verified unsigned false_two_writes_are_apart(unsigned* p, unsigned* q)
    expects (writable(p) && writable(q) && readable(p))
    ensures (result == 1u)
{
    *p = 1u;
    *q = 2u;
    return *p;
}

verified unsigned true_last_write_wins(unsigned* p, unsigned* q)
    expects (writable(p) && writable(q) && readable(q))
    ensures (result == 2u)
{
    *p = 1u;
    *q = 2u;
    return *q;
}

verified unsigned true_capability_passed_on(const unsigned* p)
    expects (readable(p))
    ensures (true)
{
    return true_read(p);
}

verified unsigned false_capability_from_nowhere(const unsigned* p)
    ensures (true)
{
    return true_read(p);
}

verified unsigned true_address_of_a_local()
    ensures (true)
{
    const unsigned x = 6u;
    return true_read(&x);
}

verified unsigned false_null_argument()
    ensures (true)
{
    return true_read(nullptr);
}
