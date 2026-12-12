// arc.mm with its C++L erased by hand, as plain Clang compiles it under ARC.

__attribute__((objc_root_class))
@interface ArcNode {
    __unsafe_unretained Class isa;
}
@property(nonatomic, strong) ArcNode* next;
@property(nonatomic, weak) ArcNode* previous;
@property(nonatomic) int weight;
+ (instancetype)node;
@end

int heavier(int weight, int extra) {
    return weight + extra;
}

int bounded(int value) {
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
