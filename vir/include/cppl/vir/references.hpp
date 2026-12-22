#pragma once

#include "cppl/vir/module.hpp"

#include <string>
#include <variant>

namespace cppl::vir {

// How a diagnostic names evidence: what its author declared it as, then the
// name as written, so a Law is never called a proof (SPEC.md PROOFSRC-005). A
// Law with a body is named through that body, which only the declarations say:
// `law_body` is whether a proof reference names one.
inline std::string describe(const Reference& reference, bool law_body = false) {
    const char* kind = std::holds_alternative<HypothesisRef>(reference.node)           ? "premise"
                       : std::holds_alternative<ProofRef>(reference.node) && !law_body ? "proof"
                                                                                       : "law";
    return std::string(kind) + " '" + reference.name + "'";
}

} // namespace cppl::vir
