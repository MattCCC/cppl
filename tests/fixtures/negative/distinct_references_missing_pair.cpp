// SPEC: STORAGE-012
//
// Only the pair stated is apart: `b` may still be the object `c` designates.
verified unsigned keep_last(unsigned& a, unsigned& b, unsigned& c)
    expects (&a != &c)
    ensures (result == old(c))
{
    a = 1u;
    b = 2u;
    return c;
}
