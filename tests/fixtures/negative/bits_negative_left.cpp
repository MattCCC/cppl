// SPEC: DEFINEDBEHAVIOR-005
// A signed operand not known to be nonnegative: twin of scaled.
verified int scaled(int x)
    expects (x <= 1000)
    ensures (result == x * 4)
{
    return x << 2;
}
