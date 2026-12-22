// The twin of dynamic_array.cpp that deletes its array by the scalar form,
// in a function that is not `verified`, so the resource checker and not the
// value lowering decides: the storage of `new[]` is released only by
// `delete[]` (C++ [expr.delete]; SPEC.md MEM-012, MEM-064), so the function is
// not covered and no object is written.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned dynamic_array_mismatch(unsigned value)
{
    unsigned* p = new unsigned[3]{};
    p[1] = value;
    unsigned v = p[1] + p[2];
    delete p;
    return v;
}
