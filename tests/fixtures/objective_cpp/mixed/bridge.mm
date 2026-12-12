// The Objective-C++ unit of the mixed build: a verified function, an
// Objective-C class calling it and the other units, and a C entry point.

#include "shared.h"

typedef struct objc_class* Class;

__attribute__((objc_root_class))
@interface Totals {
    Class isa;
}
+ (void)initialize;
+ (int)totalFor:(int)value;
@end

verified int add_one(int value)
    expects (value >= 0 && value <= 2000)
    ensures (result == value + 1)
{
    return value + 1;
}

@implementation Totals
+ (void)initialize {
}
+ (int)totalFor:(int)value {
    const int doubled = scaled(value);
    return (doubled >= 0 && doubled <= 2000 ? add_one(doubled) : 0) + plain_answer();
}
@end

extern "C" int bridge_total(int value) {
    return [Totals totalFor:value];
}
