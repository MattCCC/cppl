// SPEC: STORAGE-013
//
// Only the value of one integer object is spoken of, not a member of a record.
struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned member(const Pair* p)
    expects (readable(p))
    ensures (result == p->first)
{
    return p->first;
}
