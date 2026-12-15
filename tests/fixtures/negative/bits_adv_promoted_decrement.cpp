// SPEC: ARITH-013, EXPR-018
// `--` on an `unsigned short` of zero wraps to 65535.
verified unsigned short previous(unsigned short y)
    ensures (result == y - 1)
{
    y--;
    return y;
}
