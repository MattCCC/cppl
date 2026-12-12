// A C++ program, compiled without C++L, that calls half.cpp's verified
// functions through the erased header: it compiles as C++ and, with
// -fsyntax-only, as Objective-C++.
#include "half.h"

#include <cstdio>

int main() {
    std::printf("%d %d %u %d\n", half(10), native_only(3), half_count_of(9u), HALF_SUM(HALF_TWICE(2), 1));
    return half(HALF_TWICE(21)) == 21 ? 0 : 1;
}
