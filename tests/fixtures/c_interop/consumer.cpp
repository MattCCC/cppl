// C++L consumers need the original declaration and a bound interface.
#include "bridge.h"

verified unsigned bridge_checked(unsigned value)
    ensures (result <= 255u)
{
    return bridge_clip(value);
}
