// Proves relay through the contract of bounded_add another unit recorded.
#include "relay.hpp"

#include "bounded.hpp"

unsigned relay(unsigned x) {
    return bounded_add(x, x);
}
