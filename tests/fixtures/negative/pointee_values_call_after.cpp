// SPEC: STORAGE-013
//
// After the call the object holds what the callee's postcondition says, and
// nothing else.
verified void set_one(unsigned* p)
    expects (writable(p))
    ensures (*p == 1u)
{
    *p = 1u;
}

verified unsigned call_after(unsigned* q)
    expects (writable(q))
    expects (readable(q))
    ensures (result == 2u)
{
    set_one(q);
    return *q;
}
