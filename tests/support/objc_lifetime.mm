// RFC 0032 CLI-004, CLI-026. Check the root class without a framework.
#include "root.h"

#include <cstdio>

@interface Owned : Root {
  @public
    int* destroyed;
}
@end

@implementation Owned
- (void)dealloc {
    ++*destroyed;
    [super dealloc];
}
@end

int main() {
    int count = 0;
    Owned* object = [Owned alloc];
    if (!object)
        return 1;
    object->destroyed = &count;
    Owned* retained = [object retain];
    if (retained != object)
        return 2;
    [object dispose];
    if (count != 0)
        return 3;
    [retained release];
    std::printf("%d\n", count);
    return count == 1 ? 0 : 4;
}
