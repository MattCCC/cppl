#pragma once

// The `=` after the type arguments of a mathematical type, `@Seq<@Z>= s`.

#include "cppl/frontend/token.hpp"

#include <cstddef>
#include <optional>
#include <vector>

namespace cppl::frontend {

// C++ reads the `>`s that close type arguments and a `=` after them as one
// token, `>=` or `>>=`. In `let t : @Seq<int>= s;` the `=` ends the annotation
// and is no part of the type (GRAMMAR.md 3.1).
struct JoinedEquals {
    std::size_t token = 0;   // the one C++ reads
    std::size_t closing = 0; // how many of its bytes close type arguments
};

// The `=` joined to the type arguments that the `<` at `open` opens. Nothing
// where that `<` does not directly follow a mathematical type word, where
// nothing closes its list, or where the list ends before no such `=`.
[[nodiscard]] std::optional<JoinedEquals> joined_equals(const std::vector<Token>& tokens, std::size_t open);

} // namespace cppl::frontend
