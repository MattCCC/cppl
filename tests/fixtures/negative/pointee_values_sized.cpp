// SPEC: STORAGE-013
//
// A capability over a count of objects is not the one object a clause reads.
verified unsigned sized(const unsigned* p, unsigned n)
    expects (readable(p, n))
    expects (n > 0u)
    ensures (result == *p)
{
    return p[0];
}
