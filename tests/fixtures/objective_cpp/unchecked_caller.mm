// An Objective-C method calling a verified function with an argument its
// precondition rules out. The method is not checked code, so the call is an
// unchecked caller's: the build is accepted, no call precondition is claimed
// for it, and the function's guarantee, which rests on its precondition, is
// not owed there. No runtime check is added, so the program runs as written
// and the postcondition does not hold for that call (RFC 0032 CLI-013).
// negative/objective_cpp_checked_caller.cpp makes the same call from checked
// code, where it is refused.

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

@interface Caller : Root
- (int)callWith:(int)maximum;
@end

@implementation Caller
- (int)callWith:(int)maximum {
    return clamp(5, maximum);
}
@end

int main() {
    Caller* caller = [Caller alloc];
    std::printf("%d %d\n", [caller callWith:10], [caller callWith:-1]);
    [caller dispose];
    return 0;
}
