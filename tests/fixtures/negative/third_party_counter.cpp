// SPEC: EXPR-002
// A verified function of a third party's header writes what it is handed, beside
// a read of the same object that C++ does not order against the call. What it
// writes counts, whether or not that header is a system header.
#include "counter.hpp"

verified unsigned f()
    ensures (result == 1u)
{
    unsigned index = 0u;
    return index + (library::next_index(index), 0u);
}

int main() {
    return f() == 1u ? 0 : 1;
}
