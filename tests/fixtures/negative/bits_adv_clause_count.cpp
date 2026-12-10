// SPEC: ARITH-010, SPECEXPR-002
// A postcondition that shifts holds only where its shift is defined. Zero is
// at most every value, but nothing here bounds the count.
verified unsigned in_clause(unsigned x, int k)
    ensures (result <= (x >> k))
{
    return 0u;
}
