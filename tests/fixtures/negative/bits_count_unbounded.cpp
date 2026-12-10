// SPEC: ARITH-005, DEFINEDBEHAVIOR-004
// The count is not known to be below the width: twin of shifted_by.
verified unsigned shifted_by(unsigned x, int k)
    expects (k >= 0)
    ensures (result == x << k)
{
    return x << k;
}
