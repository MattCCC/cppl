// Objective-C in checked code, one construct a function: each is refused by
// name where it stands, in a body, a contract clause, a lambda and an unsafe
// block alike, and none is read as a C++ call, a C++ value or a C++ path, or
// skipped as if it did nothing (RFC 0032 CLI-012, CLI-016, CLI-017, CLI-018).
// objective_c_under_arc.mm holds what ARC adds. Compiled with `-fblocks`.

#include "../objective_cpp/root.h"

@interface Counter : Root
+ (int)answer;
+ (int)answer:(int)value;
@end

struct Holder {
    id object;
    int value;
};

verified int message_send()
    ensures (result == 42)
{
    return [Counter answer];
}

verified int message_in_clause(int value)
    expects ([Counter answer:value] > 0)
    ensures (result == value)
{
    return value;
}

verified int message_in_unsafe_block()
    ensures (result == 1)
{
    unsafe {
        [Counter answer];
    }
    return 1;
}

verified int message_in_lambda()
    ensures (result == 1)
{
    const auto ask = [] { return [Counter answer]; };
    return ask() > 0 ? 1 : 1;
}

verified int object_parameter(Counter* counter, int value)
    ensures (result == value)
{
    return value;
}

// The object is never touched, yet the parameter holds it: a type holding an
// Objective-C object is refused whatever the body does with it.
verified int holder_parameter(Holder holder)
    ensures (result == holder.value)
{
    return holder.value;
}

verified int object_local()
    ensures (result == 1)
{
    Counter* counter = nullptr;
    return counter == nullptr ? 1 : 1;
}

verified int holder_local()
    ensures (result == 1)
{
    Holder holder{nullptr, 1};
    return holder.value;
}

verified int selector()
    ensures (result == 1)
{
    return @selector(answer) != nullptr ? 1 : 1;
}

verified int block()
    ensures (result == 1)
{
    int (^one)(void) = ^{
        return 1;
    };
    return one();
}

verified int tried()
    ensures (result == 1)
{
    @try {
    } @finally {
    }
    return 1;
}

verified int thrown(int value)
    expects (value > 0)
    ensures (result == value)
{
    if (value < 0) {
        @throw [Root alloc];
    }
    return value;
}

verified int synchronized()
    ensures (result == 1)
{
    @synchronized([Counter alloc]) {
    }
    return 1;
}

verified int autoreleased()
    ensures (result == 1)
{
    @autoreleasepool {
    }
    return 1;
}
