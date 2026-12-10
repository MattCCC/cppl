// SPEC: CONSTRUCT-036
// A disjunction of bits can exceed either operand: twin of with_flags.
verified unsigned with_flags(unsigned x, unsigned y)
    ensures (result <= x)
{
    return x | y;
}
