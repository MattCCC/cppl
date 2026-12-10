// SPEC: ARITH-009
// The shift is on the arm `?:` selects when the count is out of range.
verified unsigned guarded_choice(unsigned x, int k)
    ensures (result <= x)
{
    return k >= 0 && k < 32 ? 0u : x >> k;
}
