// Refused under the memory safety profile, given the summary that `put` takes
// `*p` writable and gives it back writable (SPEC.md MEM-059): the object `t`
// is live where a call is given a pointer, so no version it holds is named
// (MEM-062), the member's two reads are not known to be equal, and the
// division's definedness is not proven (MEM-063). Read by
// tests/unit/resource_contract_calls_test.cpp.
struct Pair {
    unsigned a;
    unsigned b;
};

void put(int* p) {
    *p = 5;
}

unsigned across_call(unsigned x, unsigned d) {
    Pair t;
    int y = 0;
    t.b = d;
    put(&y);
    if (t.b != 0u) {
        return x / t.b;
    }
    return 0u;
}
