// SPEC: EXCEPT-001
// A function-try-block on a verified function, attacked (SPEC.md EXCEPT-001).
// Its handler swallows the exception of the body and returns where the body's
// postcondition is claimed, which it does not meet.

verified unsigned tried(unsigned x) ensures(result == x) try {
    if (x == 7u) {
        throw x;
    }
    return x;
} catch (...) {
    return 0u;
}
