// SPEC: ARITH-009, BOUNDARYEX-001
// `||` reaches the shift only when the count is not negative, but nothing
// bounds it above.
verified unsigned guarded_or(unsigned x, int k)
    ensures (result <= 1u)
{
    if (k < 0 || (x >> k) == 0u) {
        return 0u;
    }
    return 1u;
}
