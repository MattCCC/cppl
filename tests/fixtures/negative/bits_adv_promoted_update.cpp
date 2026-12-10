// SPEC: ARITH-013, EXPR-018
// `y <<= 1` on an `unsigned char` shifts the `int` it is promoted to and
// converts the result back, a computation the update does not show.
verified unsigned char doubled(unsigned char y)
    expects (y < 128)
    ensures (result == y * 2)
{
    y <<= 1;
    return y;
}
