// SPEC: STORAGE-013
//
// A clause that calls a function whose contract speaks of an object hands it
// none.
verified unsigned value_of(const unsigned* p)
    expects (readable(p))
    ensures (result == *p)
{
    return *p;
}

verified unsigned clause_call(const unsigned* q)
    expects (readable(q))
    ensures (result == value_of(q))
{
    return *q;
}
