#pragma once

#include <cstddef>
#include <new>

// A replacement of the allocation function, defined inline in a header from a
// system directory: ill-formed, no diagnostic required
// ([replacement.functions]), and a definition the program supplies all the
// same, so the memory safety profile refuses a `new` of the unit that
// includes it (SPEC.md MEM-056).
inline void* operator new(std::size_t size) {
    static unsigned char pool[64];
    (void)size;
    return pool;
}
