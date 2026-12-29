// SPEC: STORAGE-013
//
// Across units a call owes the precondition the interface records.
#include "keep.hpp"

verified unsigned unit_unshown(const unsigned* q)
    expects (readable(q))
    ensures (result < 10u)
{
    return small(q);
}
