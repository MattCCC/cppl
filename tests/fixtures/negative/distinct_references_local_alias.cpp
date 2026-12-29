// SPEC: STORAGE-012
//
// A local reference is the object it is bound to.
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

verified unsigned local_alias()
    ensures (result == 3u)
{
    unsigned x = 3u;
    unsigned& alias = x;
    return keep_second(x, alias);
}
