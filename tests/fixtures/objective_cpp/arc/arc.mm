// An Objective-C++ unit compiled under ARC, with verified C++ in it (RFC 0032
// CLI-003, CLI-008, CLI-010). ARC retains, releases and zeroes the objects of
// the Objective-C around the checked code: strong and weak instance
// variables, a block capturing an object, an autorelease pool, a bridged cast.
// None of it is in a verified function, which is checked as in a C++ unit; the
// unit is the code arc.reference.mm, written by hand without its C++L, makes.
// Nothing here is linked or run, so it needs no runtime that has ARC.

__attribute__((objc_root_class))
@interface ArcNode {
    __unsafe_unretained Class isa;
}
@property(nonatomic, strong) ArcNode* next;
@property(nonatomic, weak) ArcNode* previous;
@property(nonatomic) int weight;
+ (instancetype)node;
@end

verified int heavier(int weight, int extra)
    expects (weight >= 0 && weight <= 1000 && extra >= 0 && extra <= 1000)
    ensures (result >= weight && result == weight + extra)
{
    return weight + extra;
}

verified int bounded(int value)
    ensures (result >= 0 && result <= 1000)
{
    if (value < 0)
        return 0;
    if (value > 1000)
        return 1000;
    return value;
}

@implementation ArcNode
+ (instancetype)node {
    return nullptr;
}

- (int)total {
    int total = 0;
    @autoreleasepool {
        for (ArcNode* node = self; node != nullptr; node = node.next) {
            total = heavier(bounded(total), bounded(node.weight));
        }
    }
    return total;
}

- (int (^)(int))adder {
    ArcNode* captured = self;
    return ^int(int extra) {
        return heavier(bounded(captured.weight), bounded(extra));
    };
}

- (void*)unretained {
    return (__bridge void*)self;
}

- (void)link:(ArcNode*)node {
    self.next = node;
    node.previous = self;
}
@end
