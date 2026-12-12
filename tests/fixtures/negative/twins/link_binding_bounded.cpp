// Twin of link_binding/bounded.cpp: halve returns more than it was given, so
// its contract is false.
#include "bounded.hpp"

unsigned bounded_add(unsigned x, unsigned y) {
    return x + y;
}

unsigned halve(unsigned x) {
    return x / 2u + 1u;
}

unsigned capped_sum(unsigned x, unsigned y) {
    return capped(x) + capped(y);
}
