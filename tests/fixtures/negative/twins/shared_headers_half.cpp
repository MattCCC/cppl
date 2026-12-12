// Refused twin of fixtures/shared_headers/half.cpp (tests/negative/refused_twins.sh):
// the same program, except that half returns one more than half its argument,
// which breaks the contract half.h states for it.
#include "half.h"

int half(int value) {
    return value / 2 + 1;
}

half_count half_count_of(half_count count) {
    return count / 2u;
}

int native_only(int value) {
    return value;
}
