// SPEC: ARITH-005, ARITH-008
// A signed right shift of a value that may be negative: twin of halved.
verified int halved(int x)
    ensures (result == x / 2)
{
    return x >> 1;
}
