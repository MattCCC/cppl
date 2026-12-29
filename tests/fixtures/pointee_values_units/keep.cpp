// SPEC: STORAGE-013, TUBOUND-004
//
// The definitions the interface of this unit records with what their contracts
// say of the objects they are handed.
#include "keep.hpp"

verified unsigned small(const unsigned* p)
    expects (readable(p))
    expects (*p < 10u)
    ensures (result < 10u)
{
    return *p;
}

verified void raise(unsigned* p)
    expects (writable(p))
    expects (readable(p))
    ensures (*p == old(*p) + 1u)
{
    ++*p;
}
