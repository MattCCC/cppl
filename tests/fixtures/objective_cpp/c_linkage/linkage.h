/* The C interface of checked.cpp and checked.mm, which define it with verified
 * functions, read as written by C, Objective-C, C++ and Objective-C++ alike:
 * unmangled symbols, one of them hidden, and a structure passed by value
 * (RFC 0032 CLI-029). */

#ifndef CPPL_TEST_LINKAGE_H
#define CPPL_TEST_LINKAGE_H

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

struct linkage_span {
    int first;
    long long length;
    unsigned char flags;
};

int linkage_clamp(int value, int maximum);
long long linkage_end(struct linkage_span span);
__attribute__((visibility("hidden"))) int linkage_hidden_twice(int value);

/* The size and member offsets of struct linkage_span, as the unit defining
 * this function was compiled with them. */
void linkage_layout(size_t layout[4]);

#ifdef __cplusplus
}
#endif

#endif
