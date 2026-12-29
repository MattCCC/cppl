// SPEC: STORAGE-013
//
// A declaration that leaves out what the definition's contract says of the
// object declares another contract.
verified unsigned small(const unsigned* p)
    expects (readable(p))
    ensures (result < 10u);

verified unsigned unit_unstated(const unsigned* q)
    expects (readable(q))
    ensures (result < 10u)
{
    return small(q);
}
