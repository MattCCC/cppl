// RFC 0032: CLI-029
// The twin of objective_cpp/c_linkage/exported.cpp: `exported_twice`, whose
// contract its header's `extern "C"` declaration states, returns one more than
// twice its argument, and is refused at its definition, whoever calls it.

#include "exported.h"

int exported_twice(int value) {
    return value * 2 + 1;
}
