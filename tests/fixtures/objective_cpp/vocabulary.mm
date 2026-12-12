// Objective-C names that are C++L words, and C++L words in strings and
// comments, in a unit with a verified function: none of them is read as C++L,
// and each reaches the native compiler as written (RFC 0032 CLI-007). The
// program is the one vocabulary.reference.mm writes without the verified
// function's contract.
//
// A comment naming verified int f() ensures (result > 0), unsafe { } and law L.
/* proof p proves (true) { } expects (x) @Z @N */

#include "root.h"

#include <cstdio>
#include <cstring>

verified int twice(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 2)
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
