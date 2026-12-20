// SPEC: FFI-011. The C-linkage contract must constrain the definition.
#include "bridge.h"

unsigned bridge_clip(unsigned value) {
    return value > 255u ? 256u : value;
}
