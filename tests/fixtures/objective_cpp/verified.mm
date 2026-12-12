// A verified C++ function in an Objective-C++ unit, called from an
// Objective-C method (RFC 0032 section 5). The function is checked as it would
// be in a C++ unit, erased, and the program is the one verified.reference.mm
// writes by hand (CLI-008, CLI-010).

#include "root.h"

#include <cstdio>

verified int clamp(int value, int maximum)
    expects (maximum >= 0)
    ensures (result >= 0 && result <= maximum)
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
