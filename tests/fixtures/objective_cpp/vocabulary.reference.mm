// vocabulary.mm erased by hand, as SPEC.md Annex M says each construct
// erases: the same program written in ordinary Objective-C++.
//
// A comment naming verified int f() ensures (result > 0), unsafe { } and law L.
/* proof p proves (true) { } expects (x) @Z @N */

#include "root.h"

#include <cstdio>
#include <cstring>

int twice(int value)


{
    return value * 2;
}

@interface Vocabulary : Root {
    int proof;
    int law;
    int _verified;
}
@property(nonatomic) int verified;
- (id)init;
- (int)proof;
- (int)unsafe;
- (int)law:(int)value proof:(int)other;
- (int)ensures:(int)value expects:(int)other;
@end

@implementation Vocabulary
@synthesize verified = _verified;
- (id)init {
    proof = 3;
    law = 4;
    _verified = 5;
    return self;
}
- (int)proof {
    return proof;
}
- (int)unsafe {
    return proof + law;
}
- (int)law:(int)value proof:(int)other {
    return value + other + law;
}
- (int)ensures:(int)value expects:(int)other {
    return twice(value) + other;
}
@end

int main() {
    Vocabulary* words = [[Vocabulary alloc] init];
    SEL selectors[] = {@selector(proof), @selector(verified), @selector(unsafe), @selector(law:proof:)};
    const char* text = "verified int f() ensures (result > 0) unsafe { } @Z";
    std::printf("%d %d %d %d %d %zu %d %s\n", [words proof], words.verified, [words unsafe], [words law:1 proof:2],
                [words ensures:10 expects:1], std::strlen(text), selectors[3] != nullptr, text);
    [words dispose];
    return 0;
}
