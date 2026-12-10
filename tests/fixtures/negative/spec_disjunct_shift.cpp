// SPEC: EXPR-016, SPECEXPR-002, ARITH-010
// The left operand of this `||` shifts by a count nothing bounds, so it is no
// well-defined specification expression. That the right operand holds of 0
// must not hide it.
verified unsigned in_clause(unsigned x, int k)
    ensures (result == (x >> k) || result == 0u)
{
    return 0u;
}
