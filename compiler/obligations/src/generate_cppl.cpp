#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/vir/module.hpp"

#include <vector>

namespace cppl::obligations {

Program generate(const vir::Module& module, const elaboration::Result& elaborated, diagnostics::Engine& engine,
                 const Imports& imports, const CaseAutomation& automation, std::vector<ProofTrace>* traces) {
    std::vector<DefinitionRefusal> refusals;
    refusals.reserve(elaborated.rejected_functions.size());
    for (const auto& entry : elaborated.rejected_functions)
        refusals.push_back({entry.symbol, entry.name, entry.reason, entry.shape});
    return generate_from_vir(module,
                             {elaborated.law_symbols, elaborated.laws_with_refused_proofs, refusals,
                              &elaborated.required_index_definitions, &elaborated.unknown_causes},
                             engine, imports, automation, traces);
}

} // namespace cppl::obligations
