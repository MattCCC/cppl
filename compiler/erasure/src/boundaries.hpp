#pragma once

#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"

namespace cppl::erasure::detail {

// Check the token boundaries of the proof-only spans in a recognized
// reading before applying them to either a source unit or a shared header.
[[nodiscard]] bool checked_boundaries(const frontend::TokenStream& stream, const frontend::Syntax& syntax);

} // namespace cppl::erasure::detail
