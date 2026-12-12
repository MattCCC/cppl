// Objective-C and C++ exceptions with their cleanup in one Objective-C++
// unit, beside a verified function. `cppl` compiles every function here as
// Clang does (RFC 0032 CLI-004, CLI-010): the test compares the code of both.
// Which exceptions one function can catch is the runtime's: the GNU runtime
// gives an Objective-C++ function the Objective-C personality, which does not
// catch a C++ exception, so the program runs only where the runtime's
// personality catches both.

#include "root.h"

#include <cstdio>
#include <stdexcept>
#include <string>

verified int halved(int value)
    expects (value >= 0 && value <= 1000)
    ensures (result >= 0 && result <= 500)
{
    return value / 2;
}

struct Counted {
    int* count;
    explicit Counted(int* target) : count(target) {}
    ~Counted() { *count += 1000; }
};

static int objective_c_thrown_and_cleaned() {
    int cleaned = 0;
    @try {
        Counted counted(&cleaned);
        @throw [Root alloc];
    } @catch (Root* caught) {
        [caught dispose];
        cleaned += 1;
    } @finally {
        cleaned += 10;
    }
    return cleaned;
}

static int cpp_thrown_and_cleaned() {
    int cleaned = 0;
    try {
        Counted counted(&cleaned);
        throw std::runtime_error("native");
    } catch (const std::runtime_error& error) {
        cleaned += static_cast<int>(std::string(error.what()).size()) * 100;
    }
    return cleaned;
}

int main() {
    std::printf("%d %d %d\n", objective_c_thrown_and_cleaned(), cpp_thrown_and_cleaned(), halved(41));
    return 0;
}
