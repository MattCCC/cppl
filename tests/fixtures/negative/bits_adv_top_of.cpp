// SPEC: ARITH-005, CONSTRUCT-034
// The top bit of a 64-bit value shifted down by 63 is 1 for half of them.
verified unsigned long long top_of(unsigned long long x)
    ensures (result == 0ull)
{
    return x >> 63;
}
