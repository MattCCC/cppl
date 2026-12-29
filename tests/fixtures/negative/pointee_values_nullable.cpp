// SPEC: STORAGE-013
//
// A capability stated only where the pointer is not null grants nothing a
// clause may read under.
verified unsigned nullable(const unsigned* p)
    expects (p == nullptr || readable(p))
    ensures (result == *p)
{
    return 0u;
}
