// Refused under the memory safety profile: nothing an initialization stores in
// a member is named (SPEC.md MEM-062). The constructor's call leaves the
// member at a version of the call's, whose contents no variable names, so the
// member's two reads are not known to be equal and the division's definedness
// is not proven (MEM-063). Read by
// tests/unit/resource_member_functions_test.cpp.
struct Made {
    Made(unsigned start) : a(start), b(0u) {}
    unsigned a;
    unsigned b;
};

unsigned constructed_only(unsigned x, unsigned d) {
    Made m(d);
    if (m.a != 0u) {
        return x / m.a;
    }
    return 0u;
}
