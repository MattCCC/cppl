// SPEC: TUBOUND-004, PURE-008
// `cross_tu/guarded_client.cpp` with the precondition of `scaled`, which the
// postcondition of `tripled` applies, stated otherwise: below 2000 here and
// below 1000 in the unit that proved `tripled`. The postcondition owes that
// precondition, so the one recorded is not the one declared here, and the
// claim below, which rests on it, is refused with it.

inline verified pure unsigned scaled(unsigned x)
    expects (x < 2000u)
    ensures (result == 3u * x)
{
    return 3u * x;
}

inline verified pure unsigned wrapped(unsigned x)
    ensures (result == 3u * (x & 63u))
{
    return scaled(x & 63u);
}

verified unsigned tripled(unsigned x)
    expects (x < 100u)
    ensures (result == scaled(x));

verified unsigned relayed(unsigned x)
    ensures (result == wrapped(x));

verified unsigned uses_tripled(unsigned x)
    expects (x < 50u)
    ensures (result == 3u * x)
{
    return tripled(x);
}

verified unsigned uses_relayed(unsigned x)
    ensures (result == 3u * (x & 63u))
{
    return relayed(x);
}
