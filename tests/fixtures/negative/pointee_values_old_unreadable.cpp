// SPEC: STORAGE-013
//
// What the call found in an object is spoken of only where the object may be
// read; `writable` says it may be written.
verified void old_unreadable(unsigned* p)
    expects (writable(p))
    ensures (*p == old(*p))
{}
