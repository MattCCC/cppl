// SPEC: STORAGE-013
//
// What the calling body knew of an object does not survive a call that may
// write it.
verified void set_one(unsigned* p)
    expects (writable(p))
    ensures (*p == 1u)
{
    *p = 1u;
}

verified unsigned call_written_before(unsigned* q)
    expects (writable(q))
    expects (readable(q))
    ensures (result == 5u)
{
    *q = 5u;
    set_one(q);
    return *q;
}
