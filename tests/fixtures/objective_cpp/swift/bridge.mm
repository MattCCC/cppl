// The Objective-C++ bridge between Swift and verified C++L, compiled by cppl:
// scale.h's verified function with C linkage, whose contract is proven here,
// a verified C++ function, and the Objective-C class Swift calls, which calls
// both as an unchecked caller (RFC 0032 CLI-013, CLI-029, CLI-033).
// bridge.reference.mm is this unit with its C++L erased by hand.

#import "Bridge.h"
#include "scale.h"

int swift_scale(int value) {
    return value * 3;
}

verified int clamp_input(int value)
    ensures (result >= 0 && result <= 1000)
{
    if (value < 0)
        return 0;
    if (value > 1000)
        return 1000;
    return value;
}

@implementation CPLBridge
+ (int)clampedScale:(int)value {
    return swift_scale(clamp_input(value));
}
@end
