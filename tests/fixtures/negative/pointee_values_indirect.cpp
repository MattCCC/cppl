// SPEC: STORAGE-013
//
// Only the object a pointer parameter designates is spoken of, not one a
// pointer it designates does.
verified unsigned indirect(const unsigned* const* p)
    expects (readable(p))
    ensures (result == **p)
{
    return 0u;
}
