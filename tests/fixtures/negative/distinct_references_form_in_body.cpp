// SPEC: STORAGE-012
//
// A body compares no addresses of what its parameters designate.
verified unsigned in_body(unsigned& a, unsigned& b)
    ensures (result == old(b))
{
    if (&a != &b) {
        a = 1u;
    }
    return b;
}
