// SPEC: TUBOUND-002, CONTRACTCOMP-001
// A contract that is only declared was proven by nobody this unit knows of.
#include "provider.hpp"

verified unsigned false_relies_on_a_declaration(unsigned n)
    ensures (result < 10u)
{
    return small(n);
}

verified void false_relies_on_a_declared_effect(unsigned& n)
    ensures (n == old(n) + 1u)
{
    raise(n);
}

verified unsigned true_calls_nothing(unsigned n)
    ensures (result < 10u)
{
    return n % 10u;
}
