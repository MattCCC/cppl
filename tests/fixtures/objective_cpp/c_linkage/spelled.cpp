// Verified functions that state their own linkage, each with a linkage
// specification of its own rather than a block around it: `extern "C"` before
// a definition and before a declaration with the contract, `extern "C"` with
// GNU attributes, and `extern "C++"`. Each contract is proven at the
// definition, and a C caller is an unchecked caller (RFC 0032 CLI-013,
// CLI-029). The e2e test also compiles this text as Objective-C++.
// spelled.reference.cpp is this unit with its C++L erased by hand.

#include "spelled.h"

extern "C" verified int spelled_clamp(int value, int maximum)
    expects (maximum >= 0)
    ensures (result >= 0 && result <= maximum)
{
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

extern "C" __attribute__((visibility("hidden"))) verified int spelled_hidden_twice(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 2)
{
    return value * 2;
}

extern "C" __attribute__((visibility("default"))) verified int spelled_exported(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value + 3)
{
    return value + 3;
}

extern "C" verified int spelled_declared(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value + 1);

int spelled_declared(int value) {
    return value + 1;
}

extern "C++" verified int spelled_mangled(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 4)
{
    return value * 4;
}

extern "C" int spelled_through_mangled(int value) {
    return value >= 0 && value <= 1000 ? spelled_mangled(value) : -1;
}
