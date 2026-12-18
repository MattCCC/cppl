#pragma once

#include "cppl/source/location.hpp"
#include "cppl/vir/module.hpp"

#include <optional>
#include <string>

namespace cppl::vir {

struct StructureError {
    source::SourceLocation location;
    std::string reason;
};

// Check the shape of the whole module before traversing it for
// observations, definitions or obligations (ARCH-VIR-001). Visibility,
// versions, dispatch and evidence are checked in their own scopes.
[[nodiscard]] std::optional<StructureError> check_structure(const Module& module);

} // namespace cppl::vir
