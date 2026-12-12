// What ARC adds to Objective-C in checked code, one construct a function:
// qualified object locals, retained and released implicitly, an aggregate
// holding one, which ARC destroys implicitly, and a bridged cast, which moves
// an object into or out of ARC's ownership. Each is refused by name, never
// ignored (RFC 0032 CLI-017). Compiled with `-fobjc-arc`.

#include "../objective_cpp/root.h"

struct Strong {
    __strong id object;
    int value;
};

verified int strong_local()
    ensures (result == 1)
{
    __strong id object = nullptr;
    return object == nullptr ? 1 : 1;
}

verified int weak_local()
    ensures (result == 1)
{
    __weak id object = nullptr;
    return object == nullptr ? 1 : 1;
}

verified int strong_aggregate()
    ensures (result == 1)
{
    Strong held{nullptr, 1};
    return held.value;
}

// ARC destroys the parameter, releasing its object, whatever the body does.
verified int strong_parameter(Strong held)
    ensures (result == held.value)
{
    return held.value;
}

verified int bridged(void* raw)
    ensures (result == 1)
{
    return (__bridge id)raw == nullptr ? 1 : 1;
}
