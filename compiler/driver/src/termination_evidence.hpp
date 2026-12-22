#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/clang/runtime_domain.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"

#include <vector>

namespace cppl::driver::detail {

// What the ordinary verification of `program` established of the loops of
// each verified definition of the unit, by its identity (USR), for the memory
// safety profile's admission of a modeled program that may iterate (SPEC.md
// MEM-060). A definition's loops are listed only where its whole verification
// is proven outright and states no precondition: its contract is a proven,
// total-correctness claim of `closure` resting on nothing assumed, as is every
// contract of the unit it was proven through, and every obligation of its body
// is PROVEN by the kernel relative to no premise. Then each loop statement of
// its verified body that states a measure is listed by where it stands, which
// erasure keeps in the runtime unit; a loop with none is not. Otherwise the
// record says why none is. Nothing here is evidence the resource checker
// reads: the admission only decides from it whether a modeled program that
// may iterate is given to the checker.
[[nodiscard]] clangbridge::TerminationEvidences termination_evidence(
    const obligations::Program& program, const std::vector<obligations::ObligationResult>& results,
    const obligations::TrustClosure& closure, const vir::Module& module, const clangbridge::TranslationUnit& unit);

} // namespace cppl::driver::detail
