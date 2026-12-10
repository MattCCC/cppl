// SPEC: ARITH-010, EXPR-018
// A value below 256 doubled is not below 256: the invariant is not preserved.
verified unsigned loop_doubles(unsigned x)
    ensures (result <= 255u)
{
    unsigned y = x & 0x7Fu;
    while (y != 0u && y < 256u)
        invariant (y <= 255u)
        decreases (512u - y)
    {
        y <<= 1;
    }
    return y;
}
