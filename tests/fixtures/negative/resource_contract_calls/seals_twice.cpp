// Refused by the resource checker under the memory safety profile, given the
// summaries that `seals` and `seals_twice` each take `*p` writable and give it
// back readable (SPEC.md MEM-059): after the first call the caller holds a
// share of the object, which is not the whole the second call takes
// (MEM-019). Read by tests/unit/resource_contract_calls_test.cpp.
void seals(int* p) {
    *p = 5;
}

void seals_twice(int* p) {
    seals(p);
    seals(p);
}
