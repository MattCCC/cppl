// SPEC: STORAGE-012
//
// A call of another unit's function with one object for the two parameters its
// contract states apart (fixtures/distinct_references_units).
#include "keep.hpp"

verified unsigned same_object()
    ensures (result == 3u)
{
    unsigned x = 3u;
    return keep_second(x, x);
}
