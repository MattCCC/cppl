// The twin of dynamic_array.cpp that reads one element past the end of its
// array, in a function that is not `verified`, so the resource checker and
// not the value lowering decides: the read owes a bound the kernel cannot
// prove (SPEC.md MEM-020, MEM-057, MEM-064), so the function is not covered
// and no object is written.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned dynamic_array_beyond(unsigned value)
{
    unsigned* p = new unsigned[3]{};
    p[1] = value;
    unsigned v = p[1] + p[3];
    delete[] p;
    return v;
}
