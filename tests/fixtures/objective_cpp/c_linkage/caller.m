/* caller.c's calls made from an Objective-C method: an Objective-C unit, with
 * no C++L, calling the verified functions of checked.cpp or checked.mm through
 * linkage.h as an unchecked caller (RFC 0032 CLI-013, CLI-029). */

#include "linkage.h"

#include <stdio.h>

__attribute__((objc_root_class))
@interface LinkageCaller {
    Class isa;
}
+ (void)initialize;
+ (int)run;
@end

@implementation LinkageCaller
+ (void)initialize {
}
+ (int)run {
    size_t layout[4];
    linkage_layout(layout);
    const int same = layout[0] == sizeof(struct linkage_span) &&
                     layout[1] == offsetof(struct linkage_span, first) &&
                     layout[2] == offsetof(struct linkage_span, length) &&
                     layout[3] == offsetof(struct linkage_span, flags);
    struct linkage_span span = {40, 2, 7};
    printf("%d %d %d %lld %d %s\n", linkage_clamp(-3, 9), linkage_clamp(5, 9), linkage_clamp(5, -1),
           linkage_end(span), linkage_hidden_twice(21), same ? "layout same" : "layout differs");
    return 0;
}
@end

int main(void) {
    return [LinkageCaller run];
}
