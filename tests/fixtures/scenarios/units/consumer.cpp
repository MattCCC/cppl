// SPEC: TUBOUND-002, CONTRACTCOMP-001
// IMPORTS: provider.unit.cpp
// A call into another unit is known by the contract that unit proved.
#include "provider.hpp"

verified unsigned true_uses_the_contract(unsigned n)
    ensures (result < 20u)
{
    const unsigned a = small(n);
    const unsigned b = small(n + 1u);
    return a + b;
}

verified unsigned false_knows_the_body(unsigned n)
    ensures (result == n % 10u)
{
    return small(n);
}

verified unsigned false_forgets_the_premise(unsigned n)
    ensures (true)
{
    return half(n);
}

verified unsigned true_shows_the_premise(unsigned n)
    expects (n % 2u == 0u)
    ensures (result * 2u == n)
{
    return half(n);
}

verified unsigned true_object_from_another_unit()
    ensures (result == 5u)
{
    const Point p{3u, 1u};
    const Point q = moved(p, 1u);
    return q.x + q.y;
}

verified unsigned true_changed_by_another_unit()
    ensures (result == 2u)
{
    unsigned n = 1u;
    raise(n);
    return n;
}

verified unsigned false_not_changed_by_another_unit()
    ensures (result == 1u)
{
    unsigned n = 1u;
    raise(n);
    return n;
}
