// SPEC: FFI-001, FFI-008, ABI-001, BIND-003
// Use the very prototypes that the consumer gave to cppl-vir.
#include "ffi.h"

int main(void) {
    if (minimum(0u, 42u) != 0u || minimum(42u, 0u) != 0u || minimum(42u, 42u) != 42u)
        return 1;
    return echo(1ul) != 1ul || echo(~0ul) != ~0ul;
}
