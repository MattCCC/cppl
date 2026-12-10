// SPEC: ARITH-005, DEFINEDBEHAVIOR-004
// A 64-bit operand shifted by 64 is undefined: the count equals the width.
verified unsigned long long past_top(unsigned long long x)
    ensures (result == 0ull)
{
    return x << 64;
}
