// SPEC: STORAGE-013
//
// A subscript on the pointer is not the dereference a clause reads.
verified unsigned element(const unsigned* p)
    expects (readable(p))
    ensures (result == p[0])
{
    return *p;
}
