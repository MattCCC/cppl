// The refused twin of declared_first.cpp (SPEC.md TU-003, MEM-059). The
// declaration of `put` states `writable(p)` and its definition `readable(p)`.
// The declarations of one function state one contract, so no compile admits
// the unit and no summary is derived of either statement.
verified void put(unsigned* p)
    expects (writable(p));

verified void put(unsigned* p)
    expects (readable(p))
{
}

unsigned stored()
{
    unsigned x = 1u;
    put(&x);
    x = 2u;
    return x;
}
