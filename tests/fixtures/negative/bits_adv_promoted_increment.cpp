// SPEC: ARITH-013, EXPR-018
// `++` on an `unsigned char` adds one at `int` and converts the sum back, so
// 255 becomes 0, not 256.
verified unsigned char next(unsigned char y)
    ensures (result == y + 1)
{
    ++y;
    return y;
}
