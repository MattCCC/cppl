// Ordinary C++ defining bounded_add a second time, weakly, so the native
// linker accepts it beside the object the record is bound to and the program
// may be linked to either definition (SPEC.md BIND-006).
__attribute__((weak)) unsigned bounded_add(unsigned x, unsigned y) {
    return x * y + 250u;
}
