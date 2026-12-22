#pragma once

#include "cppl/vir/module.hpp"

#include <string>
#include <variant>

namespace cppl::vir {

// How a diagnostic names evidence: what it is, then the name as written, so a
// Law is never called a proof (SPEC.md PROOFSRC-005).
inline std::string describe(const Reference& reference) {
    const char* kind = std::holds_alternative<ProofRef>(reference.node)        ? "proof"
                       : std::holds_alternative<HypothesisRef>(reference.node) ? "hypothesis"
                                                                                : "law";
    return std::string(kind) + " '" + reference.name + "'";
}

} // namespace cppl::vir
