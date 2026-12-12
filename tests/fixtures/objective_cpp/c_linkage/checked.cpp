// linkage.h's functions defined in a C++ unit and verified. The header gives
// them C linkage, which these definitions keep: each contract is proven here,
// at the definition, and a C or Objective-C caller is an unchecked caller (RFC
// 0032 CLI-013, CLI-029). checked.reference.cpp is this unit with its C++L
// erased by hand.

#include "linkage.h"

verified int linkage_clamp(int value, int maximum)
    expects (maximum >= 0)
    ensures (result >= 0 && result <= maximum)
{
    if (value < 0)
        return 0;
    if (value > maximum)
        return maximum;
    return value;
}

verified long long linkage_end(linkage_span span)
    expects (span.first >= 0 && span.first <= 1000000 && span.length >= 0 && span.length <= 1000000)
    ensures (result >= span.length)
{
    return span.first + span.length;
}

verified int linkage_hidden_twice(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 2)
{
    return value * 2;
}

void linkage_layout(size_t layout[4]) {
    layout[0] = sizeof(linkage_span);
    layout[1] = offsetof(linkage_span, first);
    layout[2] = offsetof(linkage_span, length);
    layout[3] = offsetof(linkage_span, flags);
}
