// SPEC: STORAGE-012
//
// Two reference parameters of the caller, which nothing states to be different
// objects.
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

verified unsigned two_references(unsigned& p, unsigned& q)
    ensures (result == old(q))
{
    return keep_second(p, q);
}
