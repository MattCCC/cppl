// verified.mm erased by hand, as SPEC.md Annex M says each construct erases:
// the same program written in ordinary Objective-C++.

#include "root.h"

#include <cstdio>

int clamp(int value, int maximum)


{
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

@interface Calculator : Root
- (int)calculate:(int)value;
@end

@implementation Calculator
- (int)calculate:(int)value {
    return clamp(value, 100);
}
@end

int main() {
    Calculator* calculator = [Calculator alloc];
    std::printf("%d %d %d\n", [calculator calculate:-5], [calculator calculate:50], [calculator calculate:500]);
    [calculator dispose];
    return 0;
}
