// SPEC: DEFINEDBEHAVIOR-005
// A signed result the type may not hold: twin of scaled.
verified int scaled(int x)
    expects (x >= 0)
    ensures (result == x * 4)
{
    return x << 2;
}
