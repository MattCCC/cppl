// SPEC: STORAGE-012
//
// A parameter passed by value is an object of the callee, of which the caller
// owes nothing.
verified unsigned by_value(unsigned& a, unsigned b)
    expects (&a != &b)
    ensures (result == b)
{
    a = 1u;
    return b;
}
