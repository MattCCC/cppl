/* A C program calling exported.cpp's verified function through the erased
 * form of exported.h, with no C++L: an unchecked caller (RFC 0032 CLI-013,
 * CLI-029, CLI-032). */

#include "exported.h"

#include <stdio.h>

int main(void) {
    printf("%d\n", exported_twice(21));
    return 0;
}
