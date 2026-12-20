// Only bridge_clip has a verified contract. The ABI glue borrows the
// caller's memory synchronously and never retains a pointer or a callback.
#include "bridge.h"

#include <stddef.h>

unsigned bridge_clip(unsigned value) {
    return value > 255u ? 255u : value;
}

size_t bridge_size() {
    return sizeof(BridgeSample);
}

size_t bridge_value_offset() {
    return offsetof(BridgeSample, value);
}

BridgeSample bridge_apply(BridgeSample sample, BridgeVisit visit, void* context) {
    sample.value = bridge_clip(sample.value);
    if (visit != nullptr)
        visit(context, &sample);
    return sample;
}

int bridge_buffer(unsigned* values, size_t count) {
    if (values == nullptr && count != 0)
        return -1;
    for (size_t i = 0; i < count; ++i)
        values[i] = bridge_clip(values[i]);
    return 0;
}

bool bridge_in_range(unsigned value) {
    return bridge_clip(value) == value;
}
