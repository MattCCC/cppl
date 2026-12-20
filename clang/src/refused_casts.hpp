#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>

// The casts and byte views a verified body may not use, refused by name
// (refused_casts.cpp, where each is documented).
namespace cppl::clangbridge::detail {

// The original integer place for a read through a const reference cast.
std::optional<CXCursor> integer_reference_source(CXCursor cast);

// A direct same-type static reference cast preserves the named object.
std::optional<CXCursor> named_reference_source(CXCursor cast);

// Why the body `body` of a verified function is refused, when it casts a
// pointer or reference to another type, removes `const`, tests or assumes a
// dynamic type, or reads or writes an object's bytes: the first such use in
// source order, outside the unsafe blocks marked with `prefix`.
std::optional<std::string> refused_cast(CXCursor body, const std::string& prefix);

// Whether `cast` is shown to convert to a type that is no reference, so what it
// forms is a value and names no object.
bool casts_to_value(CXCursor cast);

} // namespace cppl::clangbridge::detail
