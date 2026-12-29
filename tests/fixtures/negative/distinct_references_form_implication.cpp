// SPEC: STORAGE-012
//
// The comparison is read only as a conjunct of a precondition that is a plain
// condition.
verified unsigned implication(unsigned& a, unsigned& b, bool known)
    expects (known ==> &a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
