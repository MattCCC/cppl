// SPEC: DEFINEDBEHAVIOR-004
// An unsigned count owes no lower bound, but 32 is still past the width.
verified unsigned by_unsigned(unsigned x, unsigned k)
    expects (k <= 32u)
    ensures (result == x >> k)
{
    return x >> k;
}
