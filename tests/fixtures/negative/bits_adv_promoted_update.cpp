// SPEC: ARITH-013, EXPR-018
// `y <<= 1` on an `unsigned char` shifts the `int` it is promoted to and
// converts the result back, so a bit shifted past the type is lost.
verified unsigned char doubled(unsigned char y)
    ensures (result == y * 2)
{
    y <<= 1;
    return y;
}
