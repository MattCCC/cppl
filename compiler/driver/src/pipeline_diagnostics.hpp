#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/vir/module.hpp"
#include "pipeline.hpp"

#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

std::optional<std::string> written_text(const std::string& path);

diagnostics::Severity convert(clangbridge::Severity severity);
diagnostics::Category convert(clangbridge::Category category);
// What follows from the contracts proven for partial correctness only: a
// warning at each, `PipelineOutcome::loops_may_not_end` where a loop is why, and
// the refusal of a command under which Clang takes such a loop to end (SPEC.md
// CORRECT-001 to CORRECT-007).
void settle_partial_contracts(const PipelineRequest& request, const obligations::Program& program,
                              const vir::Module& module, const clangbridge::TranslationUnit& unit,
                              PipelineOutcome& outcome, diagnostics::Engine& engine);
// The first thing the analysis of a function and that of its erased text observe
// differently of its ABI, for the message that refuses it (TUBOUND-004).
[[nodiscard]] std::string abi_difference(const clangbridge::Function* verified, const clangbridge::Function* erased);
// What a warning says of the laws of a source file that a verification interface
// has no room for, where `where` names the source files that it is about, or
// nothing where it leaves out none of them.
[[nodiscard]] std::string omitted_laws(const std::vector<obligations::LeftOutLaw>& omitted, std::string_view where);
inline constexpr std::string_view kOmittedLawNote =
    "a unit that states such a law without a proof is refused unless it proves the law itself";
// The same as a warning on the source file of the unit whose interface it is.
void warn_omitted_laws(const std::vector<obligations::LeftOutLaw>& omitted, diagnostics::Engine& engine);

} // namespace cppl::driver::detail
