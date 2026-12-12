// RFC 0032: CLI-029
// The twin of objective_cpp/c_linkage/checked.cpp: `linkage_hidden_twice`, a
// verified function with C linkage, returns one more than twice its argument,
// and is refused at its definition, whoever calls it.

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
    return value * 2 + 1;
}

void linkage_layout(size_t layout[4]) {
    layout[0] = sizeof(linkage_span);
    layout[1] = offsetof(linkage_span, first);
    layout[2] = offsetof(linkage_span, length);
    layout[3] = offsetof(linkage_span, flags);
}
