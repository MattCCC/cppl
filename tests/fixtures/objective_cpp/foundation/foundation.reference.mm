// foundation.mm with its C++L erased by hand, as plain Clang compiles it.

#import <Foundation/Foundation.h>

#include <cstdio>

int clamp_count(int count) {
    if (count < 0)
        return 0;
    if (count > 100)
        return 100;
    return count;
}

long long scaled_total(long long total, int factor) {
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
