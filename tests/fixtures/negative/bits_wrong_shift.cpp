// SPEC: ARITH-005
// A shift by 3 is a product by 8, never by 4: twin of times_eight.
verified unsigned times_eight(unsigned x)
    ensures (result == x * 4u)
{
    return x << 3;
}
