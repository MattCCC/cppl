// SPEC: CONTRACT-001 CONTRACT-002 CONTRACT-009 LOOP-002 VERIFIED-008
// SPEC: VERIFIED-009 EXCEPT-001 JUDGMENT-007
verified unsigned next_below(unsigned n, unsigned i)
    expects (i + 1u < n)
    ensures (result < n)
{
    return i + 1u;
}

verified unsigned missing_entry(unsigned n, unsigned i)
    expects (i < n)
    ensures (result < n)
{
    return next_below(n, i);
}

verified unsigned bad_back_edge(unsigned n)
    expects (n < 10u)
    ensures (result <= n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
    {
        i += 2u;
        continue;
    }
    return i;
}

verified unsigned wrong_normal_exit(unsigned x, bool fail)
    ensures (result == old(x))
{
    if (fail)
        throw 7;
    ++x;
    return x;
}
