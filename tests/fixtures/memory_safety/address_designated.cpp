// The address of an element through a subscript, and of an object through a
// reference: each owes that the object is there, which it is, so the
// functions are covered (SPEC.md MEM-055, MEM-057). The verified function
// makes the unit one the compile verifies.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned address_designated(unsigned value)
{
    unsigned a[2] = {};
    a[1] = value;
    unsigned* q = &a[1];
    return *q;
}

unsigned address_referenced(unsigned value)
{
    unsigned x = value;
    unsigned& r = x;
    unsigned* q = &r;
    return *q;
}
