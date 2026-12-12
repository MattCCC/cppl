// A root class of the test programs' own, so an Objective-C++ program runs
// against the Objective-C runtime alone, with no framework (RFC 0032 CLI-026).
// The runtime functions it calls are in the GNU runtime and in Apple's. Every
// program includes it once.

#ifndef CPPL_TEST_ROOT_H
#define CPPL_TEST_ROOT_H

#include <cstddef>

typedef struct objc_class* Class;
typedef struct objc_object {
    Class isa;
}* id;

extern "C" id class_createInstance(Class, std::size_t);
extern "C" std::size_t class_getInstanceSize(Class);
extern "C" id object_dispose(id);

__attribute__((objc_root_class))
@interface Root {
    Class isa;
}
+ (void)initialize;
+ (id)alloc;
- (void)dispose;
@end

@implementation Root
+ (void)initialize {
}
+ (id)alloc {
    return class_createInstance(self, class_getInstanceSize(self));
}
- (void)dispose {
    object_dispose(self);
}
@end

#endif
