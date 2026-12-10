// SPEC: ARITH-005, CONSTRUCT-033
// The bits shifted out at the top are gone: shifting back does not restore
// them.
verified unsigned round_trip(unsigned x)
    ensures (result == x)
{
    return (x << 2) >> 2;
}
