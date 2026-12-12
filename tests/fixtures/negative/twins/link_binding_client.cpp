// Twin of link_binding/client.cpp: half of what relay returns, plus 100, need
// not stay below 200, so relayed_half's contract is false.
#include "bounded.hpp"
#include "relay.hpp"

verified unsigned relayed_half(unsigned x)
    expects (x < 10u)
    ensures (result < 200u)
{
    return halve(relay(x)) + 100u;
}

int main() {
    return relayed_half(6u) == 106u ? 0 : 1;
}
