/* A header shared between C++L and native consumers (SPEC.md TU-005 to
 * TU-010): C-linkage declarations, macros, nested conditionals, includes and
 * an Objective-C section, with C++L constructs among them. half.cpp proves its
 * contracts. half.erased.h is what `--cppl-emit-erased-header` writes for it,
 * byte for byte, with HALF_EXTRAS=2 defined so that every line holding C++L
 * is read. HALF_LIMIT is the configuration's: a contract checked under one
 * limit is not used under another. */
#ifndef CPPL_FIXTURE_HALF_H
#define CPPL_FIXTURE_HALF_H

#include <stddef.h>
#include "half_types.h"

#ifndef HALF_LIMIT
#define HALF_LIMIT 1000000
#endif
#define HALF_TWICE(value) ((value) * 2)
#define HALF_SUM(first, second) \
    ((first) + (second))

#ifdef __cplusplus
extern "C" {
#endif

verified int half(int value)
    expects (value >= 0 && value <= HALF_LIMIT) // the contract's own comment
    ensures (result >= 0 && result <= value);

int native_only(int value); /* untouched */

#if defined(HALF_EXTRAS)
#  if HALF_EXTRAS > 1
verified int half_extra(int value) expects (value >= 0) ensures (result >= 0);
#  else
int half_extra(int value);
#  endif
#endif

verified half_count half_count_of(half_count count)
    expects (count < 100u)
#if HALF_LIMIT > 0
    ensures (result <= count)
#endif
    ;

#ifdef __cplusplus
}
#endif

#ifdef __cplusplus
law halving_shrinks(unsigned value)
    proves (value / 2u <= value);

pure inline unsigned half_identity(unsigned value) { return value; }
#endif

#ifdef __OBJC__
#  ifdef __cplusplus
verified int half_bridged(int value) expects (value >= 0) ensures (result <= value);
#  endif
__attribute__((objc_root_class))
@interface HLFHalver
- (int)half:(int)value;
@property int proof;
@end
verified int half_after_end(int value) expects (value >= 0) ensures (result <= value);
#endif

#endif
