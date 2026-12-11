// SPEC: VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004
// A local declared without an initializer handed to a callee that is not
// shown to assign it before any other use on every path by which it returns,
// attacked (SPEC.md VERIFIED-041, DEFINEDBEHAVIOR-010, STORAGE-004): a callee
// that assigns it only in a loop that may run no times, one whose `goto`
// passes the assignment, one whose `switch` has no `default`, one whose
// unsafe block reads it first, one that breaks out of a loop before
// assigning it and one whose only assignment reads it on its right side; and
// a local assigned only by calls in a loop that may run no times, read after
// the loop. Each call or read is refused. The counterparts, each callee
// assigning before any other use, are in `out_parameter_adversarial.cpp`.

unsigned observed = 0u;

verified void in_loop(unsigned& r, unsigned n)
    expects (n < 10u)
    ensures (true)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        r = i;
        i = i + 1u;
    }
}

verified unsigned use_loop(unsigned n)
    expects (n < 10u)
    ensures (true)
{
    unsigned r;
    in_loop(r, n);
    return r;
}

verified void skipped(unsigned& r, bool c)
    ensures (true)
{
    if (c) {
        goto done;
    }
    r = 1u;
done:
    return;
}

verified unsigned use_skipped(bool c)
    ensures (true)
{
    unsigned r;
    skipped(r, c);
    return r;
}

verified void switched(unsigned& r, unsigned k)
    ensures (true)
{
    switch (k) {
        case 0u:
            r = 1u;
            break;
        case 1u:
            r = 2u;
            break;
    }
}

verified unsigned use_switched(unsigned k)
    ensures (true)
{
    unsigned r;
    switched(r, k);
    return r;
}

verified void peeked(unsigned& r, unsigned x)
    ensures (r == x)
{
    unsafe {
        observed = r;
    }
    r = x;
}

verified unsigned use_peeked(unsigned x)
    ensures (result == x)
{
    unsigned r;
    peeked(r, x);
    return r;
}

verified void broke(unsigned& r, bool c)
    ensures (true)
{
    while (true)
        invariant (true)
    {
        if (c) {
            break;
        }
        r = 1u;
        return;
    }
}

verified unsigned use_broke(bool c)
    ensures (true)
{
    unsigned r;
    broke(r, c);
    return r;
}

verified void self_assign(unsigned& r, unsigned x)
    ensures (true)
{
    r = r * 0u + x;
}

verified unsigned use_self(unsigned x)
    ensures (true)
{
    unsigned r;
    self_assign(r, x);
    return r;
}

verified void set_out(unsigned& r, unsigned x)
    ensures (r == x)
{
    r = x;
}

verified unsigned use_loop_call(unsigned n)
    expects (n < 10u)
    ensures (true)
{
    unsigned r;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        set_out(r, i);
        i = i + 1u;
    }
    return r;
}
