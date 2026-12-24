// An array `new[]` made, an element written, two read and the array deleted
// by `delete[]` (SPEC.md MEM-064), in a function that is not `verified`: the
// compile lowers its body and the resource checker covers it. The value
// lowering of a verified body admits a confined scalar owner only (SPEC.md
// CONSTRUCT-075), so a verified body would be refused before the profile's
// resource program. The verified function makes the unit one the compile
// verifies.
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned dynamic_array(unsigned value) {
    unsigned* p = new unsigned[3]{};
    p[1] = value;
    unsigned v = p[1] + p[2];
    delete[] p;
    return v;
}
