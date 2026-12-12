// spelled.cpp with its C++L erased by hand, as plain Clang compiles it.

#include "spelled.h"

extern "C" int spelled_clamp(int value, int maximum) {
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

extern "C" __attribute__((visibility("hidden"))) int spelled_hidden_twice(int value) {
    return value * 2;
}

extern "C" __attribute__((visibility("default"))) int spelled_exported(int value) {
    return value + 3;
}

extern "C" int spelled_declared(int value);

int spelled_declared(int value) {
    return value + 1;
}

extern "C++" int spelled_mangled(int value) {
    return value * 4;
}

extern "C" int spelled_through_mangled(int value) {
    return value >= 0 && value <= 1000 ? spelled_mangled(value) : -1;
}
