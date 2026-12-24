// Functions reserved to the implementation: one with C language linkage, whose
// symbol is its plain name, and one in namespace `std`. Neither is covered, nor
// is a call of either; a function of the same name in a namespace of the
// program's is, and so is its caller (SPEC.md MEM-052, MEM-058). One with C
// linkage and a name of the C library is refused in every unit (DECLCOVER-031).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

extern "C" void leave(int) {}

unsigned continues(unsigned value) {
    leave(0);
    return value;
}

namespace std {
unsigned clamp_one(unsigned value) {
    return value;
}
} // namespace std

namespace own {
void leave(int) {}
} // namespace own

unsigned stays(unsigned value) {
    own::leave(0);
    return value;
}
