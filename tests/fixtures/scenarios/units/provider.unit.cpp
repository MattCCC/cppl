// Proves what provider.hpp states, for the scenarios that import it.
#include "provider.hpp"

unsigned small(unsigned n) {
    return n % 10u;
}

unsigned half(unsigned n) {
    return n / 2u;
}

Point moved(const Point& p, unsigned by) {
    return Point{p.x + by, p.y};
}

void raise(unsigned& n) {
    ++n;
}
