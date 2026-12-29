// SPEC: STORAGE-012
//
// The conjunct states that two parameters are different objects; its negation
// states nothing this implementation reads.
verified unsigned negated(unsigned& a, unsigned& b)
    expects (!(&a != &b))
    ensures (result == old(b))
{
    return b;
}
