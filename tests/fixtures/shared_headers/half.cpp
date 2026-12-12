// The definitions of half.h's verified functions. Each contract is the one the
// header states, proven here (SPEC.md TU-002) and recorded in this unit's
// verification interface for C++L callers (SPEC.md TUBOUND-002). Native
// callers use half.erased.h and are unchecked callers (RFC 0032 CLI-013).
#include "half.h"

int half(int value) {
    return value / 2;
}

half_count half_count_of(half_count count) {
    return count / 2u;
}

int native_only(int value) {
    return value;
}
