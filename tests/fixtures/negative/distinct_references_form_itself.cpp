// SPEC: STORAGE-012
//
// An object is not stated apart from itself.
verified unsigned itself(unsigned& a, unsigned& b)
    expects (&a != &a)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
