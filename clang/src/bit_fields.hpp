#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"

#include <clang-c/Index.h>
#include <expected>
#include <optional>
#include <string>
#include <vector>

// Bit-fields of the program's own classes as the bridge models them (SPEC.md
// DECLCOVER-011, CONSTRUCT-122), documented in bit_fields.cpp.
namespace cppl::clangbridge::detail {

// The type bit-field `field`'s storage has, given its declared type converted
// as `declared`, or why it is not modeled.
std::expected<Type, std::string> bit_field_type(CXCursor field, const Type& declared);

// The bit-field an access names, parentheses and implicit nodes aside, when it
// names one: a member access, or a name a structured binding binds to it.
std::optional<CXCursor> accessed_bit_field(CXCursor access);

// Why the bit-field `field` is not modeled, given the unit's refinements
// `known`, or nothing when it is modeled or is no bit-field.
std::optional<std::string> unmodeled_bit_field_member(CXCursor field, const std::vector<Selection::Refinement>& known);

// Why the bit-field member access `access` names is not modeled, given the
// unit's refinements `known`, or nothing when it names a modeled bit-field or
// none at all.
std::optional<std::string> unmodeled_bit_field(CXCursor access, const std::vector<Selection::Refinement>& known);

// A read of the bit-field member expression `cursor`, or of a name a structured
// binding binds to a bit-field, given `value` read from its storage: that value
// at the type C++ gives the expression. `known` are the
// unit's refinements, which the field's declared type may name.
Expr widened_bit_field(Expr value, CXCursor cursor, const std::vector<Selection::Refinement>& known);

// `value` written to a place of type `place`, at `at`: converted into the
// storage where the place is a narrow bit-field and the value is not already
// one of its storage.
Expr stored_in_bit_field(Expr value, const Type& place, CXCursor at);

} // namespace cppl::clangbridge::detail
