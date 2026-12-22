// The twin of objects.cpp that reads a member of a default-initialized object
// before any write of it: the lowering states the read, and the resource
// checker refuses it, since the member's value is indeterminate (SPEC.md
// MEM-011, MEM-066). The verified function beside it gives the unit its
// checked erased bytes.
struct Pair {
    unsigned first;
    unsigned second;
};

verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned pairs(unsigned a) {
    Pair d;
    d.first = a;
    return d.second;
}
