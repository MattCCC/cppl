/* A C program calling the verified functions of checked.cpp or checked.mm
 * through linkage.h, with no C++L: an unchecked caller, which passes
 * linkage_clamp a maximum its precondition rules out, and is owed nothing for
 * that call (RFC 0032 CLI-013, CLI-029). It prints what each call returns, and
 * whether the structure it passes has the layout the defining unit has. */

#include "linkage.h"

#include <stdio.h>

int main(void) {
    size_t layout[4];
    linkage_layout(layout);
    const int same = layout[0] == sizeof(struct linkage_span) &&
                     layout[1] == offsetof(struct linkage_span, first) &&
                     layout[2] == offsetof(struct linkage_span, length) &&
                     layout[3] == offsetof(struct linkage_span, flags);
    struct linkage_span span = {40, 2, 7};
    printf("%d %d %d %lld %d %s\n", linkage_clamp(-3, 9), linkage_clamp(5, 9), linkage_clamp(5, -1),
           linkage_end(span), linkage_hidden_twice(21), same ? "layout same" : "layout differs");
    return 0;
}
