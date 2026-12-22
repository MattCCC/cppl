// The twin of arrays.cpp in a function that is not `verified`: the compile
// lowers its body and the resource checker decides it. The read one element
// past the end of the array owes a bound the kernel cannot prove (MEM-020,
// MEM-057), so the function is not covered and no object is written. The
// verified function makes the unit one the compile verifies.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned arrays_past_end(unsigned value)
{
    unsigned a[3] = {};
    a[1] = value;
    return a[3];
}
