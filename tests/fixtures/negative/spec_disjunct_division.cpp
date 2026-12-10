// SPEC: EXPR-016, SPECEXPR-002, ARITH-010
// The left operand of this `||` divides by a value that may be zero, so it is
// no well-defined specification expression. That the right operand holds of 0
// must not hide it.
verified unsigned in_clause(unsigned x, unsigned y)
    ensures (result == x / y || result == 0u)
{
    return 0u;
}
