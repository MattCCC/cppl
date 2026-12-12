// A program proven through the contracts of relay and halve, which other
// units recorded. Its compile can only report that reliance as conditional:
// what it holds of the program is established where a cppl link checks that
// it links the objects those records are bound to (SPEC.md BIND-005).
#include "bounded.hpp"
#include "relay.hpp"

verified unsigned relayed_half(unsigned x)
    expects (x < 10u)
    ensures (result < 200u)
{
    return halve(relay(x));
}

int main() {
    return relayed_half(6u) == 6u ? 0 : 1;
}
