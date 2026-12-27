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
extern "C" id object_dispose(id);

__attribute__((objc_root_class))
@interface Root {
    Class isa;
#if !__has_feature(objc_arc)
    std::size_t owners;
#endif
}
+ (void)initialize;
+ (id)alloc;
#if !__has_feature(objc_arc)
- (id)retain;
- (void)release;
- (void)dealloc;
#endif
- (void)dispose;
@end

@implementation Root
+ (void)initialize {
}
+ (id)alloc {
#if __has_feature(objc_arc)
    return class_createInstance(self, 0);
}
- (void)dispose {
    object_dispose(self);
}
#else
    Root* instance = class_createInstance(self, 0);
    if (instance)
        instance->owners = 1;
    return instance;
}
// The programs are single-threaded. On Apple the exception machinery
// owns a reference until the catch exits, even after the caller disposes
// of the reference it acquired from alloc.
- (id)retain {
    if (owners == static_cast<std::size_t>(-1))
        __builtin_trap();
    ++owners;
    return self;
}
- (void)release {
    if (owners == 0)
        __builtin_trap();
    if (--owners == 0)
        [self dealloc];
}
- (void)dealloc {
    object_dispose(self);
}
- (void)dispose {
    [self release];
}
#endif
@end

#endif
