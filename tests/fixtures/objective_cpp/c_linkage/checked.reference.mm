// checked.mm with its C++L erased by hand, as plain Clang compiles it.

#include "root.h"
#include "linkage.h"

int linkage_clamp(int value, int maximum) {
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

long long linkage_end(linkage_span span) {
    return span.first + span.length;
}

int linkage_hidden_twice(int value) {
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
