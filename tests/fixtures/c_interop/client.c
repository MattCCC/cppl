/* The native consumer sees no proof syntax and supplies no evidence. */
#include "bridge.h"

#include <limits.h>
#include <stddef.h>

#ifdef __cplusplus
#error The native client must be compiled as C
#endif

static void observe(void* context, const BridgeSample* sample) {
    unsigned* seen = context;
    if (sample->value == 255u && sample->gain == 1.5 && sample->tag == 7u)
        ++*seen;
}

int main(void) {
    unsigned seen = 0;
    unsigned values[] = {0u, 254u, 255u, 256u, UINT_MAX};
    BridgeSample sample = {1.5, UINT_MAX, 7};
    BridgeSample result;
    if (bridge_size() != sizeof sample || bridge_value_offset() != offsetof(BridgeSample, value))
        return 1;
    if (bridge_clip(0u) != 0u || bridge_clip(255u) != 255u || bridge_clip(UINT_MAX) != 255u)
        return 2;
    result = bridge_apply(sample, observe, &seen);
    if (seen != 1u || result.value != 255u || result.gain != 1.5 || result.tag != 7u || sample.value != UINT_MAX)
        return 3;
    result = bridge_apply(result, NULL, NULL);
    if (result.value != 255u || seen != 1u)
        return 4;
    if (bridge_buffer(NULL, 0) != 0 || bridge_buffer(NULL, 1) != -1)
        return 5;
    if (bridge_buffer(values, sizeof values / sizeof values[0]) != 0 || values[0] != 0u ||
        values[1] != 254u || values[2] != 255u || values[3] != 255u || values[4] != 255u)
        return 6;
#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 199901L
    if (!bridge_in_range(255u) || bridge_in_range(256u))
        return 7;
#endif
    return 0;
}
