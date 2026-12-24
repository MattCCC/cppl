#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>

// Storage that lies where its type does not allow, as a packed class places
// its members (misaligned_storage.cpp; SPEC.md DEFINEDBEHAVIOR-011).
namespace cppl::clangbridge::detail {

// Why `body` may not be verified where it hands on such storage outside an
// unsafe block, by a reference, by a pointer or to a member function. Generated
// names begin with `prefix`.
[[nodiscard]] std::optional<std::string> misaligned_storage(CXCursor body, const std::string& prefix);

} // namespace cppl::clangbridge::detail
