// Uses twice.h's contract through the verification interface twice.mm
// records. No body of twice is visible here, so the goal below closes only
// with the imported contract, and only when the interface was proven in this
// unit's own language mode (RFC 0032 CLI-020). client.cpp is the same use in a
// C++ unit.

#include "twice.h"

verified int quadruple(int value)
    expects (value >= 0 && value <= 500)
    ensures (result == value * 4)
{
    return twice(twice(value));
}

typedef struct objc_class* Class;

__attribute__((objc_root_class))
@interface Quadrupler {
    Class isa;
}
+ (int)quadruple:(int)value;
@end

@implementation Quadrupler
+ (int)quadruple:(int)value {
    return value >= 0 && value <= 500 ? quadruple(value) : 0;
}
@end
