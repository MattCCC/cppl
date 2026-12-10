// SPEC: ARITH-005, DEFINEDBEHAVIOR-004
// A count of a signed type may be negative: twin of shifted_by.
verified unsigned shifted_by(unsigned x, int k)
    expects (k < 32)
    ensures (result == x << k)
{
    return x << k;
}
