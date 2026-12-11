#include "guarded.hpp"

unsigned tripled(unsigned x) {
    return 3u * x;
}

unsigned relayed(unsigned x) {
    return 3u * (x & 63u);
}
