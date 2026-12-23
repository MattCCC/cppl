// Refused by the resource checker under the memory safety profile, given the
// summary that `seals` takes `*p` writable and gives it back readable
// (SPEC.md MEM-059): the half the callee gave up is gone for the caller, so
// the lifetime of the local cannot be ended and its function is left holding
// the share where it returns (MEM-019). Read by
// tests/unit/resource_contract_calls_test.cpp.
void seals(int* p) {
    *p = 5;
}

int local_sealed() {
    int x = 0;
    seals(&x);
    return x;
}
