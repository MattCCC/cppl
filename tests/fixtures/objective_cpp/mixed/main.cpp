// The mixed build's entry point, an ordinary C++ unit.

#include "shared.h"

#include <cstdio>

int main() {
    std::printf("%d %d\n", bridge_total(10), bridge_total(5000));
    return 0;
}
