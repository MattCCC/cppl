// Refused by the resource checker under the memory safety profile, given the
// summary that `unwritten` takes `*p` writable and gives it back readable
// (SPEC.md MEM-059): the contents it never wrote are not given back as
// initialized ones, so its return does not leave its contract's outcome
// (MEM-019). Read by tests/unit/resource_contract_calls_test.cpp.
void unwritten(int* p) {}
