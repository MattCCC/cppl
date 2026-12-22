// A read through a pointer to a member of a class object whose block has
// ended: the lowering states the read, and the resource checker refuses it,
// naming where the storage it designates was released (SPEC.md MEM-013,
// MEM-066). The verified function beside it gives the unit its checked erased
// bytes.
struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned member(unsigned a) {
    unsigned* m = &a;
    {
        Pair p = {a, a};
        m = &p.second;
    }
    return *m;
}
