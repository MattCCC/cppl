/* SPEC: TU-007, FFI-001. A native Objective-C or Objective-C++ caller.
 * Only the erased header is on the include path. The range check belongs
 * to this adapter and the verified function returns no negative value. */
#include <exported.h>
#include <limits.h>
#include <stddef.h>
#include <stdio.h>

__attribute__((objc_root_class))
@interface CPPLDoubler {
    Class isa;
}
+ (void)initialize;
+ (int)twice:(int)value;
@end

@implementation CPPLDoubler
+ (void)initialize {
}
+ (int)twice:(int)value {
    if (value < 0 || value > 1000) {
        return -1;
    }
    return exported_twice(value);
}
@end

int main(void) {
    const int inputs[] = {INT_MIN, -1, 0, 21, 1000, 1001, INT_MAX};
    const int expected[] = {-1, -1, 0, 42, 2000, -1, -1};
    for (size_t i = 0; i < sizeof(inputs) / sizeof(inputs[0]); ++i) {
        const int result = [CPPLDoubler twice:inputs[i]];
        if (result != expected[i]) {
            fprintf(stderr, "twice:%d returned %d, expected %d\n", inputs[i], result, expected[i]);
            return 1;
        }
    }
    return 0;
}
