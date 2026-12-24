// Functions reserved to the implementation: one with C language linkage, which
// may be a function of the C library whose meaning the compiler assumes, and
// one in namespace `std`. Neither is covered, nor is a call of either; a
// function of the same name in a namespace of the program's is, and so is its
// caller (SPEC.md MEM-052, MEM-058).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

extern "C" void exit(int) {}

unsigned continues(unsigned value) {
    exit(0);
    return value;
}

namespace std {
unsigned clamp_one(unsigned value) {
    return value;
}
} // namespace std

namespace own {
void exit(int) {}
} // namespace own

unsigned stays(unsigned value) {
    own::exit(0);
    return value;
}
