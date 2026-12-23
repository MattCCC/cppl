// Refused by the resource checker under the memory safety profile, given the
// summaries that `seals` and `writes_sealed` each take `*p` writable and give
// it back readable (SPEC.md MEM-059): after the call the caller holds a share
// of the object, and a write needs the object held whole (MEM-011). Read by
// tests/unit/resource_contract_calls_test.cpp.
void seals(int* p) {
    *p = 5;
}

int writes_sealed(int* p) {
    seals(p);
    *p = 1;
    return 0;
}
