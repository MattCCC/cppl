// The twin of dynamic_value.cpp that deletes its object twice. The value
// lowering of a verified body admits a confined owner with one matching
// `delete` only (SPEC.md CONSTRUCT-075), so it refuses the body before the
// profile's resource program does; the resource checker refuses the same body
// as a use of storage already released (MEM-013, MEM-056).
verified unsigned dynamic_twice(unsigned x)
    ensures (result == x)
{
    unsigned* p = new unsigned(x);
    unsigned v = *p;
    delete p;
    delete p;
    return v;
}
