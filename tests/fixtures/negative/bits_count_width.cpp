// SPEC: ARITH-005, DEFINEDBEHAVIOR-004
// A count equal to the width is undefined, constant or not.
verified unsigned times_eight(unsigned x)
    ensures (result == x << 32)
{
    return x << 32;
}
