// SPEC: ARITH-009, BOUNDARYEX-001
// The shift is evaluated before the guards that would bound its count: `&&`
// selects its right operand by its left, never the other way.
verified unsigned guarded(unsigned x, int k)
    ensures (result <= 1u)
{
    if ((x << k) > 0u && k >= 0 && k < 32) {
        return 1u;
    }
    return 0u;
}
