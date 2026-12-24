// The twin of dynamic_value.cpp in a unit that includes, from a system
// directory, a header defining a replacement of the allocation function
// inline. The program models the library's allocation function; a definition
// of one the program supplies, in a header or not, is refused by name, so the
// function using `new` is not covered (SPEC.md MEM-056). Compiled with
// `-isystem` naming tests/fixtures/memory_safety/system.
#include <replacement.hpp>

verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

unsigned dynamic_replaced(unsigned x) {
    unsigned* p = new unsigned(x);
    unsigned v = *p;
    delete p;
    return v;
}
