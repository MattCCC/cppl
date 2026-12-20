/* SPEC: TU-005, TU-006, FFI-011. The ABI is shared by C and C++. */
#ifndef CPPL_FIXTURE_C_BRIDGE_H
#define CPPL_FIXTURE_C_BRIDGE_H

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct BridgeSample {
    double gain;
    unsigned value;
    unsigned char tag;
} BridgeSample;

typedef void (*BridgeVisit)(void* context, const BridgeSample* sample);

verified unsigned bridge_clip(unsigned value)
    ensures (result <= 255u);

size_t bridge_size(void);
size_t bridge_value_offset(void);
BridgeSample bridge_apply(BridgeSample sample, BridgeVisit visit, void* context);
int bridge_buffer(unsigned* values, size_t count);

#if defined(__cplusplus) || (defined(__STDC_VERSION__) && __STDC_VERSION__ >= 199901L)
#ifndef __cplusplus
#include <stdbool.h>
#endif
bool bridge_in_range(unsigned value);
#endif

#ifdef __cplusplus
}
#endif
#endif
