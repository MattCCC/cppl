/* A C program that calls half.cpp's verified functions through the erased
 * header, as an unchecked caller (RFC 0032 CLI-013, CLI-029). It compiles as C
 * and, with -fsyntax-only, as Objective-C. */
#include <stdio.h>

#include "half.h"

int main(void) {
    printf("%d %d %u %d\n", half(10), native_only(3), half_count_of(9u), HALF_SUM(HALF_TWICE(2), 1));
    return half(HALF_TWICE(21)) == 21 ? 0 : 1;
}
