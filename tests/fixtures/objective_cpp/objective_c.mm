// Objective-C with no C++L in it, under an Objective-C++ name, for a compile
// that selects Objective-C for it with `-x objective-c`, or with `-ObjC` for a
// copy under a C++ name. Its `@` words are Objective-C's, so C++L finds no
// construct of its own in it, and the unit is the code Clang makes of it (RFC
// 0032 CLI-001), which e2e/objective_cpp.sh shows. It is plain C beside its
// classes, since Clang reads no C++ in Objective-C.

typedef struct objc_class* Class;

__attribute__((objc_root_class))
@interface Counter {
    Class isa;
    int count;
}
- (int)next;
@end

@protocol Named
- (int)name;
@end

@implementation Counter
- (int)next {
    count = count + 1;
    return count;
}
@end

int counted(Counter* counter) {
    SEL step = @selector(next);
    (void)step;
    return [counter next] + [counter next] + (int)sizeof(@encode(int));
}
