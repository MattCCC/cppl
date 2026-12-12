/* The C interface of spelled.cpp, whose verified functions state their C
 * linkage themselves, read by C as written (RFC 0032 CLI-029). */

#ifndef CPPL_TEST_SPELLED_H
#define CPPL_TEST_SPELLED_H

#ifdef __cplusplus
extern "C" {
#endif

int spelled_clamp(int value, int maximum);
__attribute__((visibility("hidden"))) int spelled_hidden_twice(int value);
int spelled_exported(int value);
int spelled_declared(int value);
int spelled_through_mangled(int value);

#ifdef __cplusplus
}
#endif

#endif
