// SPEC: STORAGE-012
//
// Only two scalar objects are stated apart.
verified unsigned array(unsigned (&a)[2], unsigned (&b)[2])
    expects (&a != &b)
    ensures (result == old(b[0]))
{
    a[0] = 1u;
    return b[0];
}
