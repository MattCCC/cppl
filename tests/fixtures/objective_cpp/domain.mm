// The mathematical integers in an Objective-C++ unit, beside Objective-C
// declarations: `@Z` keeps its meaning (SPEC.md 19.1), and only Objective-C's
// own `@` words are read as Objective-C (RFC 0032 CLI-006, CLI-007).
// domain.cpp is the same C++L in a C++ unit, and both prove the same.

#include "root.h"

#include <cstdio>

law sum_commutes(@Z a, @Z b)
    proves (a + b == b + a);

verified int successor(int x)
    expects (x >= 0 && x < 1000)
    ensures (@Z(result) == @Z(x) + 1)
{
    return x + 1;
}

@interface Counter : Root
- (int)next:(int)value;
@end

@implementation Counter
- (int)next:(int)value {
    return successor(value);
}
@end

law exact_sum(int x, int y)
    proves (@Z(x) + @Z(y) - @Z(y) == @Z(x));

int main() {
    Counter* counter = [Counter alloc];
    std::printf("%d\n", [counter next:41]);
    [counter dispose];
    return 0;
}
