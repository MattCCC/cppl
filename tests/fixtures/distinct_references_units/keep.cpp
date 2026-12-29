// SPEC: STORAGE-012, TUBOUND-004
#include "keep.hpp"

verified unsigned keep_second(unsigned& a, unsigned& b)
    expects (&a != &b)
    ensures (result == old(b))
{
    a = 1u;
    return b;
}
