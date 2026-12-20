// A native caller provides no proof of the C++ preconditions. Both methods
// guard the values they forward, including the first value outside each range.
@interface Doubler
+ (int)twice:(int)value;
@end

@interface Quadrupler
+ (int)quadruple:(int)value;
@end

int main(void) {
    if ([Doubler twice:-1] != 0 || [Doubler twice:0] != 0 || [Doubler twice:17] != 34 ||
        [Doubler twice:1000] != 2000 || [Doubler twice:1001] != 0)
        return 1;
    if ([Quadrupler quadruple:-1] != 0 || [Quadrupler quadruple:0] != 0 || [Quadrupler quadruple:17] != 68 ||
        [Quadrupler quadruple:500] != 2000 || [Quadrupler quadruple:501] != 0)
        return 2;
    return 0;
}
