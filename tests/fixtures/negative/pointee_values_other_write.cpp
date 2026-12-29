// SPEC: STORAGE-013
//
// A write through another pointer may reach the object, which then holds a value
// nothing states.
verified void other_write(unsigned* p, unsigned* q)
    expects (writable(p))
    expects (writable(q))
    ensures (*p == 1u)
{
    *p = 1u;
    *q = 2u;
}
