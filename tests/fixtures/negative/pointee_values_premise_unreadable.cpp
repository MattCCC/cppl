// SPEC: STORAGE-013
//
// A precondition speaks of what the call finds in an object only where the
// object may be read.
verified void premise_unreadable(unsigned* p)
    expects (writable(p))
    expects (*p < 3u)
    ensures (*p == 1u)
{
    *p = 1u;
}
