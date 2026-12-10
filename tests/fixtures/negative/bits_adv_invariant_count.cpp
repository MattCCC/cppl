// SPEC: ARITH-010
// An invariant that shifts by an unbounded count is not a condition that
// holds, however trivially its comparison would.
verified unsigned scan(unsigned x, int k)
    ensures (result == 0u)
{
    unsigned i = 0u;
    while (i < 1u)
        invariant (i <= 1u && (x >> k) >= 0u)
        decreases (1u - i)
    {
        ++i;
    }
    return 0u;
}
