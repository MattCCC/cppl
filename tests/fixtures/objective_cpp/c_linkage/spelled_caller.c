/* A C program calling the verified functions of spelled.cpp through
 * spelled.h, with no C++L: an unchecked caller, which passes spelled_clamp a
 * maximum its precondition rules out, and is owed nothing for that call (RFC
 * 0032 CLI-013, CLI-029). It prints what each call returns. */

#include "spelled.h"

#include <stdio.h>

int main(void) {
    printf("%d %d %d %d %d %d %d\n", spelled_clamp(-3, 9), spelled_clamp(5, 9), spelled_clamp(5, -1),
           spelled_hidden_twice(21), spelled_exported(4), spelled_declared(6), spelled_through_mangled(5));
    return 0;
}
