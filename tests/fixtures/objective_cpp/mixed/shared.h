// The C interface every unit of the mixed build shares: a C++ unit, an
// Objective-C++ unit and an Objective-C unit, linked into one program by the
// native toolchain (RFC 0032 CLI-025).

#ifndef CPPL_TEST_SHARED_H
#define CPPL_TEST_SHARED_H

#ifdef __cplusplus
extern "C" {
#endif

int scaled(int value);
int bridge_total(int value);
int plain_answer(void);

#ifdef __cplusplus
}
#endif

#endif
