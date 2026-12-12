// An Objective-C++ program with Foundation, compiled by cppl with ARC and
// without it, on macOS (RFC 0032 CLI-008, CLI-010, CLI-013, CLI-026). Its
// Objective-C uses what Foundation programs use: an NSObject subclass with a
// copied property, literals, fast enumeration, a block with a __block
// variable, an autorelease pool and an exception caught with @try. Its
// verified functions are checked as in a C++ unit, and the Objective-C calling
// them is an unchecked caller. foundation.reference.mm is this program without
// its C++L.

#import <Foundation/Foundation.h>

#include <cstdio>

verified int clamp_count(int count)
    ensures (result >= 0 && result <= 100)
{
    if (count < 0)
        return 0;
    if (count > 100)
        return 100;
    return count;
}

verified long long scaled_total(long long total, int factor)
    expects (total >= 0 && total <= 1000000 && factor >= 0 && factor <= 100)
    ensures (result == total * factor)
{
    return total * factor;
}

@interface CPLTally : NSObject
@property(nonatomic, copy) NSString* name;
- (long long)tallyOf:(NSArray<NSNumber*>*)values;
@end

@implementation CPLTally
- (long long)tallyOf:(NSArray<NSNumber*>*)values {
    long long total = 0;
    for (NSNumber* value in values) {
        total += clamp_count(value.intValue);
    }
    return scaled_total(total, 2);
}
@end

int main() {
    @autoreleasepool {
        CPLTally* tally = [CPLTally new];
        tally.name = @"tally";
        NSArray<NSNumber*>* values = @[ @3, @-4, @250, @(7) ];
        NSDictionary<NSString*, NSNumber*>* labels = @{@"first" : @1};
        __block int calls = 0;
        int (^bump)(int) = ^int(int value) {
            ++calls;
            return clamp_count(value);
        };
        const int bumped = bump(500);
        int caught = 0;
        @try {
            [values objectAtIndex:10];
        } @catch (NSException* exception) {
            caught = exception.name.length > 0 ? 1 : 0;
        }
        std::printf("%s %lld %d %d %d %lu\n", tally.name.UTF8String, [tally tallyOf:values], bumped, calls, caught,
                    static_cast<unsigned long>(labels.count));
#if !__has_feature(objc_arc)
        [tally release];
#endif
    }
    return 0;
}
