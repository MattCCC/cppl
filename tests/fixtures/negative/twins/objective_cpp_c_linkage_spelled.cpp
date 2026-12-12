// RFC 0032: CLI-029
// The twin of objective_cpp/c_linkage/spelled.cpp: `spelled_declared`, whose
// contract its own `extern "C"` declaration states, returns two more than its
// argument, and is refused at its definition, whoever calls it.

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
    return value + 2;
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
