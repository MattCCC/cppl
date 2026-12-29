// SPEC: STORAGE-013
//
// An object the function may write and did not on some path holds there what
// the call found, of which nothing is known.
verified void unwritten(unsigned* p, bool write)
    expects (writable(p))
    ensures (*p == 1u)
{
    if (write) {
        *p = 1u;
    }
}
