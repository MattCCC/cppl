// SPEC: STORAGE-013
//
// Without a capability nothing says the pointer designates an object.
verified unsigned no_capability(const unsigned* p)
    ensures (result == *p)
{
    return 0u;
}
