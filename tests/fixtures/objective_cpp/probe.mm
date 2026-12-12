// Whether an Objective-C++ program links and runs here: the test programs
// need an Objective-C runtime and nothing else (RFC 0032 CLI-026).

#include "root.h"

#include <cstdio>

int main() {
    Root* root = [Root alloc];
    std::printf("%d\n", root != nullptr);
    [root dispose];
    return 0;
}
