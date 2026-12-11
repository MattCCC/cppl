#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>

// Variables of static and thread storage in a verified body (SPEC.md E.19,
// E.20, CONCUR-002, CONSTRUCT-106, CONSTRUCT-107, CONSTRUCT-108).
namespace cppl::clangbridge::detail {

// Why the local `declaration`, of static storage, named `name`, is refused
// where it is declared, or nothing for a constant a verified body may declare.
[[nodiscard]] std::optional<std::string> static_local_refusal(CXCursor declaration, const std::string& name);

// Why a read of `variable`, of static or thread storage, is refused, or
// nothing where it is not such a variable or is a constant.
[[nodiscard]] std::optional<std::string> shared_storage_refusal(CXCursor variable);

// Why `body` may hold state that outlives each call: the first thread-local
// local it declares, or a nesting deeper than is read; nothing where neither.
[[nodiscard]] std::optional<std::string> thread_local_in(CXCursor body, unsigned depth = 0);

} // namespace cppl::clangbridge::detail
