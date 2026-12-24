// The twin of address_designated.cpp that takes the address of the element
// one past the end of the array. `&a[2]` is `&*(a + 2)`, an indirection
// through a pointer that designates no object, not the offset `a + 2`: the
// bound the lowering owes of it is false, the kernel cannot prove it (MEM-020,
// MEM-055, MEM-057), so the function is not covered and no object is written.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned address_past_end(unsigned value) {
    unsigned a[2] = {};
    a[1] = value;
    unsigned* end = &a[2];
    end = &a[1];
    return *end;
}
