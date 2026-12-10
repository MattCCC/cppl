// SPEC: DEFINEDBEHAVIOR-004
// An `unsigned char` count may be as large as 255: it owes the width.
verified unsigned by_narrow(unsigned x, unsigned char k)
    ensures (result == x << k)
{
    return x << k;
}
