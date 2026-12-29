// SPEC: STORAGE-012
//
// A unit that declares another unit's function without what its contract states
// apart declares another contract than the one verified
// (fixtures/distinct_references_units).
verified unsigned keep_second(unsigned& a, unsigned& b)
    ensures (result == old(b));

verified unsigned same_object()
    ensures (result == 3u)
{
    unsigned x = 3u;
    return keep_second(x, x);
}
