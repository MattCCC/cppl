#include "profile_inputs.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"
#include "resource_contracts.hpp"
#include "termination_evidence.hpp"

#include <vector>

namespace cppl::driver::detail {

ProfileInputs profile_inputs_of(const obligations::Program& program,
                                const std::vector<obligations::ObligationResult>& results,
                                const obligations::TrustClosure& closure, const vir::Module& module,
                                const clangbridge::TranslationUnit& unit) {
    return ProfileInputs{derive_resource_contracts(unit, module),
                         termination_evidence(program, results, closure, module, unit)};
}

} // namespace cppl::driver::detail
