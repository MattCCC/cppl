#pragma once

#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"

#include <optional>
#include <string>

namespace cppl::vir {

struct StructureError {
    source::SourceLocation location;
    std::string reason;
};

// VERIFIED-037. An address aggregate carries the false nullness
// projection followed by a versioned local place. The second operand
// identifies storage and is never a projection of the pointer value.
// This validates shape only. The caller must establish the live binding.
[[nodiscard]] const PlaceRef* addressed_local(const Expr& expression);

// Check the shape of the whole module before traversing it for
// observations, definitions or obligations (ARCH-VIR-001). Visibility,
// versions, dispatch and evidence are checked in their own scopes.
[[nodiscard]] std::optional<StructureError> check_structure(const Module& module);

} // namespace cppl::vir
