// SPEC: TUBOUND-005. The imported bound permits 255.
#include "bridge.h"

verified unsigned bridge_checked(unsigned value)
    ensures (result < 255u)
{
    return bridge_clip(value);
}
