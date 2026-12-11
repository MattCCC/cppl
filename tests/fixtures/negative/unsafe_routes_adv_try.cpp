// SPEC: EXCEPT-001
// A function-try-block on a verified function, attacked (SPEC.md EXCEPT-001).
// Its handler would run where the body's postcondition is claimed, and is
// refused by name where the function is declared, before any claim is
// weighed.

verified unsigned tried(unsigned x) ensures(result == x) try { return x; } catch (...) {
    return 0u;
}
