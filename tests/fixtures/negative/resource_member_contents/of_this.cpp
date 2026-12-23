// Refused under the memory safety profile: only the members of an automatic
// class object are named (SPEC.md MEM-062). The object `this` designates is
// the caller's, so the value the assignment stores in its member names
// nothing, the member's two reads are not known to be equal, and the
// division's definedness is not proven (MEM-063). Read by
// tests/unit/resource_member_functions_test.cpp.
struct Cell {
    unsigned v;
    unsigned divide(unsigned x, unsigned d) {
        v = d;
        if (v != 0u) {
            return x / v;
        }
        return 0u;
    }
};
