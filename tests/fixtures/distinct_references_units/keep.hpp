// SPEC: STORAGE-012, TUBOUND-004
//
// A contract another unit calls by, which states its two parameters apart.
verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b));
