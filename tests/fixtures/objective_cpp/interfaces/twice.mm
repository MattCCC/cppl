// An Objective-C++ unit proving twice.h's contract beside an Objective-C
// class, and recording it in its verification interface.

#include "twice.h"

typedef struct objc_class* Class;

__attribute__((objc_root_class))
@interface Doubler {
    Class isa;
}
+ (int)twice:(int)value;
@end

int twice(int value) {
    return value * 2;
}

@implementation Doubler
+ (int)twice:(int)value {
    return value >= 0 && value <= 1000 ? twice(value) : 0;
}
@end
