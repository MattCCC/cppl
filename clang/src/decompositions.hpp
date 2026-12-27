#pragma once

#include "places.hpp"

#include <clang-c/Index.h>
#include <optional>

// Structured binding declarations (decompositions.cpp, where each is
// documented).
namespace cppl::clangbridge::detail {

[[nodiscard]] bool is_decomposition(CXCursor declaration);

[[nodiscard]] std::optional<CXCursor> decomposition_of(CXCursor binding);

[[nodiscard]] std::optional<ResolvedAccess> binding_access(CXCursor binding);

[[nodiscard]] std::optional<CXCursor> bound_member(CXCursor binding);

struct RecordBinding {
    CXCursor initializer;
    CXCursor member;
};

[[nodiscard]] std::optional<RecordBinding> record_binding(CXCursor binding);

} // namespace cppl::clangbridge::detail
