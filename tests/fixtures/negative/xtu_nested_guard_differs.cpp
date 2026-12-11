// SPEC: TUBOUND-004, PURE-008
// `cross_tu/guarded_client.cpp` with the precondition of `scaled` stated
// otherwise, below 2000 here and below 1000 in the unit that proved `relayed`,
// whose postcondition applies `wrapped`, which applies `scaled` in its body.
// Every value is computed alike, so only an identity that follows the
// precondition of every verified pure function a contract reaches, at any
// depth, tells the two contracts apart; the one recorded is not the one
// declared here, and the claim below, which rests on it, is refused with it.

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

verified unsigned relayed(unsigned x)
    ensures (result == wrapped(x));

verified unsigned uses_relayed(unsigned x)
    ensures (result == 3u * (x & 63u))
{
    return relayed(x);
}
