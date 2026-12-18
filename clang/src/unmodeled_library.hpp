#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>

// The standard library facilities a verified body may not use, refused by name
// (unmodeled_library.cpp, where the families are listed).
namespace cppl::clangbridge::detail {

// Why the body `body` of a verified function is refused, when it uses a
// standard library facility this implementation has no model of: the first such
// use in source order, outside the unsafe blocks marked with `prefix`.
std::optional<std::string> unmodeled_library_use(CXCursor body, const std::string& prefix,
                                                 bool* closed_owners = nullptr);

} // namespace cppl::clangbridge::detail
