// The Objective-C unit of the mixed build: a native compiler input, which
// C++L does not read (RFC 0032 section 3.2).

#include "shared.h"

typedef struct objc_class* Class;

__attribute__((objc_root_class))
@interface Plain {
    Class isa;
}
+ (void)initialize;
+ (int)answer;
@end

@implementation Plain
+ (void)initialize {
}
+ (int)answer {
    return 42;
}
@end

int plain_answer(void) {
    return [Plain answer];
}
