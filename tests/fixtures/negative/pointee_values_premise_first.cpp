// SPEC: STORAGE-013
//
// A clause is well defined under the clauses before it, so a precondition reads
// an object only after the one saying it may be read.
verified unsigned premise_first(const unsigned* p)
    expects (*p < 3u)
    expects (readable(p))
    ensures (result < 3u)
{
    return *p;
}
