// SPEC: STORAGE-012, TUBOUND-004
//
// A call of another unit's function owes what its contract states apart.
#include "keep.hpp"

#include <cstdio>

verified unsigned two_locals()
    ensures (result == 2u)
{
    unsigned x = 3u;
    unsigned y = 2u;
    return keep_second(x, y);
}

int main() {
    std::printf("%u\n", two_locals());
    return 0;
}
