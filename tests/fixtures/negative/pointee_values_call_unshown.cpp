// SPEC: STORAGE-013
//
// A call owes what the callee's precondition says of the object, of the value
// the calling body's own place holds.
verified unsigned small(const unsigned* p)
    expects (readable(p))
    expects (*p < 10u)
    ensures (result < 10u)
{
    return *p;
}

verified unsigned call_unshown(const unsigned* q)
    expects (readable(q))
    ensures (result < 10u)
{
    return small(q);
}
