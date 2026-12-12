// The definition of exported.h's verified function, which takes its C linkage
// and its contract from the declaration there; the contract is proven here
// (RFC 0032 CLI-029, CLI-032).

#include "exported.h"

int exported_twice(int value) {
    return value * 2;
}
