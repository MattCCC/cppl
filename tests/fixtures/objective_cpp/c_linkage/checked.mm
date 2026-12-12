// checked.cpp's verified functions with C linkage in an Objective-C++ unit,
// beside an Objective-C class that calls one of them: the same symbols,
// visibility and layout as native compilation gives them, each contract proven
// here (RFC 0032 CLI-013, CLI-029). checked.reference.mm is this unit with its
// C++L erased by hand.

#include "root.h"
#include "linkage.h"

verified int linkage_clamp(int value, int maximum)
    expects (maximum >= 0)
    ensures (result >= 0 && result <= maximum)
{
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

verified long long linkage_end(linkage_span span)
    expects (span.first >= 0 && span.first <= 1000000 && span.length >= 0 && span.length <= 1000000)
    ensures (result >= span.length)
{
    return span.first + span.length;
}

verified int linkage_hidden_twice(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 2)
{
    return value * 2;
}

void linkage_layout(size_t layout[4]) {
    layout[0] = sizeof(linkage_span);
    layout[1] = offsetof(linkage_span, first);
    layout[2] = offsetof(linkage_span, length);
    layout[3] = offsetof(linkage_span, flags);
}

@interface LinkageClamp : Root
+ (int)clampToTen:(int)value;
@end

@implementation LinkageClamp
+ (int)clampToTen:(int)value {
    return linkage_clamp(value, 10);
}
@end
