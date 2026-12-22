#pragma once
#include "math_schema.hpp"

namespace cppl::driver::math {
// SPEC: SCHEMA-030, SCHEMA-076. The member and index notation of a
// mathematical collection, `e[i]`, `e[i, j]`, `e.size()`, `e.contains(x)` and
// `e.at(i)`, as the functional observation it denotes. Both spellings then
// take one path through checking and encoding.
[[nodiscard]] Node collection_notation(const Node& n);

// SPEC: COLLECTION-002. A collection literal as it is parsed: `{}`, or
// `@Seq<T>`, `@Set<T>` or `@Map<K, V>` followed by its elements in braces.
// It is a value wherever it stands, never a type argument.
[[nodiscard]] bool collection_literal(const Node& n);

// SPEC: COLLECTION-002. Refuses `n` by name if it is a collection literal.
// A typed Law and the definitions it uses read one; nothing else does.
void refuse_literal(const Node& n);
} // namespace cppl::driver::math
