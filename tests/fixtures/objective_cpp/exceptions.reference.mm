// exceptions.mm erased by hand, as SPEC.md Annex M says each construct
// erases: the same program written in ordinary Objective-C++.

#include "root.h"

#include <cstdio>
#include <stdexcept>
#include <string>

int halved(int value)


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
