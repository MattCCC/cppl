// objective_cpp/verified.mm with its postcondition claiming one past what the
// body establishes, among Objective-C declarations: refused as the same
// function is in a C++ unit (RFC 0032 CLI-009).

typedef struct objc_class* Class;

__attribute__((objc_root_class))
@interface Calculator {
    Class isa;
}
- (int)calculate:(int)value;
@end

verified int clamp(int value, int maximum)
    expects (maximum >= 0)
    ensures (result >= 0 && result < maximum)
{
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

@implementation Calculator
- (int)calculate:(int)value {
    return clamp(value, 100);
}
@end
