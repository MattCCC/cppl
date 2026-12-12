// RFC 0032: CLI-020
// The twin of objective_cpp/interfaces/twice.cpp: `twice` returns one more
// than twice its argument.

#include "twice.h"

int twice(int value) {
    return value * 2 + 1;
}
