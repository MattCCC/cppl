// SPEC: STORAGE-013
//
// A clause stating a capability states nothing else.
verified unsigned same_clause(const unsigned* p)
    expects (readable(p) && *p < 10u)
    ensures (result < 10u)
{
    return *p;
}
