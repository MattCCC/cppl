// SPEC: STORAGE-012
//
// The comparison is read only as a conjunct of the precondition.
verified unsigned conditional(unsigned& a, unsigned& b, bool known)
    expects (known ? &a != &b : true)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
