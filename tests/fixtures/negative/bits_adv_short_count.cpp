// SPEC: DEFINEDBEHAVIOR-004
// A `short` count may be negative: a bound above it is not enough.
verified unsigned by_short(unsigned x, short k)
    expects (k < 32)
    ensures (result == x << k)
{
    return x << k;
}
