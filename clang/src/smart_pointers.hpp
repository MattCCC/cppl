#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "places.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>

namespace cppl::clangbridge::detail {

// Only complete local handles in a closed group can contribute to exact
// strong counts. No address, reference, or control block may escape.
source::RepresentationKind smart_pointer_kind(CXType type);
bool closed_owner_body(CXCursor body);
std::optional<Type> owner_parameter(CXType written);
bool owner_observations_only(CXCursor body);
// No answer for an unrelated expression. For operator* return the existing
// allocation place or the reason this handle cannot reach one.
std::optional<std::expected<std::size_t, std::string>> owner_place(CXCursor cursor, const Locals& locals);
std::optional<Expr> owner_observation(CXCursor cursor, const Locals& locals);
std::optional<Expr> owner_null_test(CXCursor cursor, const Locals& locals);
bool owner_statement(CXCursor cursor, Locals& locals, std::string& refusal);

} // namespace cppl::clangbridge::detail
