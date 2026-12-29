// SPEC: STORAGE-013, TUBOUND-004
//
// A contract that speaks of the object a pointer parameter designates, declared
// for the units that call the function.
verified unsigned small(const unsigned* p)
    expects (readable(p))
    expects (*p < 10u)
    ensures (result < 10u);

verified void raise(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 1u);
