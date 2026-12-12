/* A header shared by C++L, Objective-C++ and Swift: a verified function with C
 * linkage, whose contract bridge.mm proves. Swift reads the erased header
 * `cppl --cppl-emit-erased-header` writes for it, and calls the function as
 * an unchecked caller (RFC 0032 CLI-013, CLI-029, CLI-032, CLI-033). */

#ifndef CPPL_TEST_SCALE_H
#define CPPL_TEST_SCALE_H

#ifdef __cplusplus
extern "C" {
#endif

verified int swift_scale(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 3);

#ifdef __cplusplus
}
#endif

#endif
