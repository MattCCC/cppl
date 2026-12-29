// SPEC: STORAGE-013, TUBOUND-004
//
// A unit that calls them owes and takes what the interface records of the
// objects.
#include "keep.hpp"

#include <cstdio>

verified void raised(unsigned* q)
    expects (writable(q))
    expects (readable(q))
    ensures (*q == old(*q) + 1u)
{
    raise(q);
}

verified unsigned seen(const unsigned* q)
    expects (readable(q))
    expects (*q < 5u)
    ensures (result < 10u)
{
    return small(q);
}

int main() {
    unsigned x = 2u;
    raised(&x);
    std::printf("%u %u\n", seen(&x), x);
    return 0;
}
