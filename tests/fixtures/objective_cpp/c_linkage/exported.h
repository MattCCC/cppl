/* A header shared with C whose verified declaration states its own linkage,
 * `extern "C"` where C++ reads it, and its visibility, as a C interface
 * usually spells them. exported.cpp proves the contract; C reads the erased
 * header `cppl --cppl-emit-erased-header` writes for it (RFC 0032 CLI-029,
 * CLI-032). */

#ifndef CPPL_TEST_EXPORTED_H
#define CPPL_TEST_EXPORTED_H

#ifdef __cplusplus
extern "C"
#endif
__attribute__((visibility("default"))) verified int exported_twice(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result == value * 2);

#endif
