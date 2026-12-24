// The twin of dynamic_value.cpp in functions that are not `verified`: the
// compile lowers their bodies and the resource checker decides them, unlike
// dynamic_twice.cpp, whose verified body the value lowering refuses first.
// The second `delete` and the read after `delete` each go through a pointer
// that designates no chunk of its region at its generation, since the first
// `delete` released it (MEM-013); neither function is covered and no object
// is written (SPEC.md MEM-056).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

void deleted_twice(unsigned x) {
    unsigned* p = new unsigned(x);
    delete p;
    delete p;
}

unsigned read_after_delete(unsigned x) {
    unsigned* p = new unsigned(x);
    delete p;
    return *p;
}
