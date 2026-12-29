// SPEC: STORAGE-013
//
// An object the function reads through a pointer to const may be the one it
// writes through another pointer.
verified void const_changed(const unsigned* p, unsigned* q)
    expects (readable(p))
    expects (writable(q))
    ensures (*p == old(*p))
{
    *q = 7u;
}
