#pragma once

#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <vector>

// Variables of static and thread storage in a verified body (SPEC.md E.19,
// E.20, CONCUR-002, CONSTRUCT-106, CONSTRUCT-107, CONSTRUCT-108).
namespace cppl::clangbridge::detail {

// COVERAGE-048. A const volatile integer reference carries the ordinary
// entry obligation of a reference. A load never reuses that entry value.
[[nodiscard]] CXType entry_type(CXType written, bool verified);
[[nodiscard]] bool volatile_sample(CXCursor initializer, CXType destination, const std::vector<CXCursor>& parameters);

// Why the local `declaration`, of static storage, named `name`, is refused
// where it is declared, or nothing for a constant a verified body may declare.
[[nodiscard]] std::optional<std::string> static_local_refusal(CXCursor declaration, const std::string& name);

// Why a read of `variable`, of static or thread storage, is refused, or
// nothing where it is not such a variable or is a constant.
[[nodiscard]] std::optional<std::string> shared_storage_refusal(CXCursor variable);

// A hidden effect precluding purity, or a nesting deeper than is read.
[[nodiscard]] std::optional<std::string> hidden_effect_in(CXCursor body, unsigned depth = 0);

} // namespace cppl::clangbridge::detail
