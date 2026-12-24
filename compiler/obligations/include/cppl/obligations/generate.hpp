#pragma once

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"

#include <cstdint>
#include <functional>
#include <map>
#include <optional>
#include <span>
#include <string>
#include <unordered_map>
#include <vector>

namespace cppl::elaboration {
struct Result;
}

namespace cppl::obligations {

// Candidate evidence for a closed claim, from automation.
//
// `induction x;` asks automation for evidence in each of its cases (SPEC.md
// INDUCT-005). Obligation generation builds a written proof's evidence but does
// not depend on automation, so the caller supplies it here. What it returns is
// a candidate and nothing more: it is checked by the kernel against the case's
// claim before it is used, and the whole proof is checked again with it.
using CaseAutomation =
    std::function<std::optional<kernel::ProofTerm>(const kernel::Context&, const kernel::Proposition&)>;

// Resolved names and refusals borrowed for one generation. Only a source
// adapter can supply diagnostics for definitions or proofs lost in lowering.
// The external wire decoder requires complete definitions and supplies no
// shape exceptions or refused proofs.
struct DefinitionRefusal {
    const vir::SymbolId& symbol;
    const std::string& name;
    const std::string& reason;
    bool shape;
};

struct GenerationInputs {
    const std::map<std::string, vir::LawId>& law_symbols;
    std::span<const vir::LawId> laws_with_refused_proofs = {};
    std::span<const DefinitionRefusal> rejected_functions = {};
    // Source-level applications expanded to primitive index operations.
    const std::map<std::string, source::SourceLocation>* required_index_definitions = nullptr;
    // `Program::unknown_causes`, where a source adapter knows any.
    const std::map<std::string, std::unordered_map<std::uint32_t, std::string>>* unknown_causes = nullptr;
};

// Turns VIR and the Laws stated over it into explicit proof obligations, and
// admits the definitions the kernel is allowed to unfold while checking them
// (ARCHITECTURE.md 51).
//
// A construct that cannot be lowered produces a diagnostic and no obligation.
// It never produces a weaker obligation than the one the Law states.
//
// A verified function this unit declares and does not define is established
// only from `imports`, and only when an entry records the statement this unit
// builds from its own declaration (SPEC.md TUBOUND-003, TUBOUND-004); otherwise it is
// refused.
//
// With no `automation`, a short-form `induction x;` is refused rather than
// given evidence some other way.
//
// Given `traces`, what each written proof has left to prove before each of its
// statements is described there, refused proofs included. The program generated
// is the same with and without it.
[[nodiscard]] Program generate_from_vir(const vir::Module& module, const GenerationInputs& inputs,
                                        diagnostics::Engine& engine, const Imports& imports = {},
                                        const CaseAutomation& automation = {},
                                        std::vector<ProofTrace>* traces = nullptr);

// Compatibility entry point for the CPPL compiler.
[[nodiscard]] Program generate(const vir::Module& module, const elaboration::Result& elaborated,
                               diagnostics::Engine& engine, const Imports& imports = {},
                               const CaseAutomation& automation = {}, std::vector<ProofTrace>* traces = nullptr);

} // namespace cppl::obligations
