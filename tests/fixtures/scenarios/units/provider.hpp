// The contracts provider.unit.cpp proves. Another unit relies on them exactly
// when it imports that unit's verification interface.
#pragma once

struct Point {
    unsigned x;
    unsigned y;
};

verified unsigned small(unsigned n)
    ensures (result < 10u);

verified unsigned half(unsigned n)
    expects (n % 2u == 0u)
    ensures (result * 2u == n);

verified Point moved(const Point& p, unsigned by)
    ensures (result.x == p.x + by && result.y == p.y);

verified void raise(unsigned& n)
    ensures (n == old(n) + 1u);
