// SPEC: EXPR-018, DEFINEDBEHAVIOR-004
// A compound shift owes its count like the shift it is: twin of updated.
verified unsigned updated(unsigned x, int k)
    ensures (result == x << k)
{
    unsigned y = x;
    y <<= k;
    return y;
}
