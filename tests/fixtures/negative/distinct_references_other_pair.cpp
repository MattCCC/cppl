// SPEC: STORAGE-012
//
// The caller states another pair apart than the one it hands on.
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}

verified unsigned other_pair(unsigned& p, unsigned& q, unsigned& r)
    expects (&p != &r)
    ensures (result == old(q))
{
    return keep_second(p, q);
}
