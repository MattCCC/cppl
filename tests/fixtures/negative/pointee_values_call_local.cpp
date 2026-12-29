// SPEC: STORAGE-013
//
// A call hands the object only through a pointer parameter of the calling
// function: a local pointer's object is not followed.
verified unsigned small(const unsigned* p)
    expects (readable(p))
    expects (*p < 10u)
    ensures (result < 10u)
{
    return *p;
}

verified unsigned call_local(const unsigned* q)
    expects (readable(q))
    expects (*q < 10u)
    ensures (result < 10u)
{
    const unsigned* local = q;
    return small(local);
}
