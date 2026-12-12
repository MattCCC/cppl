// A C++L caller of half.h. Its proof needs half's contract, which it has only
// from the header with C++L and half.cpp's verification interface, never from
// the erased header (SPEC.md TU-007, TUBOUND-003, TUBOUND-004).
#include "half.h"

verified int halved(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result >= 0 && result <= value)
{
    return half(value);
}

int main() {
    return halved(8) == 4 ? 0 : 1;
}
