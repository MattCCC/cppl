// SPEC: STORAGE-012
//
// The comparison is read only as a conjunct of the precondition.
verified unsigned disjunct(unsigned& a, unsigned& b, bool known)
    expects (&a != &b || known)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
