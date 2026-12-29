// SPEC: STORAGE-012
//
// No order of addresses is modeled.
verified unsigned ordered(unsigned& a, unsigned& b)
    expects (&a < &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
