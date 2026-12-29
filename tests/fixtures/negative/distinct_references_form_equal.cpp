// SPEC: STORAGE-012
//
// That two parameters are one object is not stated this way.
verified unsigned equal(unsigned& a, unsigned& b)
    expects (&a == &b)
    ensures (result == old(a))
{
    return b;
}
