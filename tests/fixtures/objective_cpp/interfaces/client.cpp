// client.mm's use of twice.h's contract in a C++ unit: an interface proven in
// an Objective-C++ unit is not this unit's language mode, and one proven in a
// C++ unit is (RFC 0032 CLI-020).

#include "twice.h"

verified int quadruple(int value)
    expects (value >= 0 && value <= 500)
    ensures (result == value * 4)
{
    return twice(twice(value));
}
