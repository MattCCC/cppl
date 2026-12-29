// SPEC: STORAGE-012
//
// Only two scalar objects are stated apart.
struct Cell {
    unsigned value;
};

verified unsigned record(Cell& a, Cell& b)
    expects (&a != &b)
    ensures (result == old(b.value))
{
    a.value = 1u;
    return b.value;
}
