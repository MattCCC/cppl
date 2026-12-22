#pragma once

#include <cstddef>

// An allocation function a header from a system directory only declares: a
// placement form no `new` of a scalar without placement arguments selects, so
// the memory safety profile does not refuse a unit for it (SPEC.md MEM-056).
void* operator new(std::size_t size, int arena);
