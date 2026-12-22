#pragma once
#include "math_schema.hpp"

namespace cppl::driver::math {
// SPEC: SCHEMA-030, SCHEMA-076. The member and index notation of a
// mathematical collection, `e[i]`, `e[i, j]`, `e.size()`, `e.contains(x)` and
// `e.at(i)`, as the functional observation it denotes. Both spellings then
// take one path through checking and encoding.
[[nodiscard]] Node collection_notation(const Node& n);
} // namespace cppl::driver::math
