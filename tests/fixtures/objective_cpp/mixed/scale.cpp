// The C++ unit of the mixed build: verified, and exported through C.

#include "shared.h"

verified int scale_twice(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 2)
{
    return value * 2;
}

extern "C" int scaled(int value) {
    return value >= 0 && value <= 1000 ? scale_twice(value) : 0;
}
