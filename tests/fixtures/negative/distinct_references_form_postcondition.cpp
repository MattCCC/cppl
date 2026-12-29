// SPEC: STORAGE-012
//
// A postcondition states no objects apart, even those the precondition does.
verified unsigned postcondition(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (&a != &b)
{
    return b;
}
