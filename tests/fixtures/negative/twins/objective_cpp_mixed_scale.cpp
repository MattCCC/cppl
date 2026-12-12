// RFC 0032: CLI-025
// The twin of objective_cpp/mixed/scale.cpp: `scale_twice` returns one more
// than twice its argument.

#include "shared.h"

verified int scale_twice(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 2)
{
    return value * 2 + 1;
}

extern "C" int scaled(int value) {
    return value >= 0 && value <= 1000 ? scale_twice(value) : 0;
}
