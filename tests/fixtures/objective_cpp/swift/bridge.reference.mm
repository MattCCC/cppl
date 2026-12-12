// bridge.mm with its C++L erased by hand, as plain Clang compiles it, against
// the erased scale.h.

#import "Bridge.h"
#include "scale.h"

int swift_scale(int value) {
    return value * 3;
}

int clamp_input(int value) {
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
