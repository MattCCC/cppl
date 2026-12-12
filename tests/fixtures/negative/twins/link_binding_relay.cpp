// Twin of link_binding/relay.cpp: one more than the sum bounded_add promises
// below 200 may reach 200, so relay's contract is false.
#include "relay.hpp"

#include "bounded.hpp"

unsigned relay(unsigned x) {
    return bounded_add(x, x) + 1u;
}
