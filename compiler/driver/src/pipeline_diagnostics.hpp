#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"

#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

std::optional<std::string> written_text(const std::string& path);

diagnostics::Severity convert(clangbridge::Severity severity);
diagnostics::Category convert(clangbridge::Category category);
void warn_partial_contracts(const obligations::Program& program, const vir::Module& module,
                            const obligations::TrustClosure& closure, diagnostics::Engine& engine);
// What a warning says of the laws of a source file that a verification interface
// has no room for, where `where` names the source files that it is about, or
// nothing where it leaves out none of them.
[[nodiscard]] std::string omitted_laws(const std::vector<obligations::LeftOutLaw>& omitted, std::string_view where);
inline constexpr std::string_view kOmittedLawNote =
    "a unit that states such a law without a proof is refused unless it proves the law itself";
// The same as a warning on the source file of the unit whose interface it is.
void warn_omitted_laws(const std::vector<obligations::LeftOutLaw>& omitted, diagnostics::Engine& engine);

} // namespace cppl::driver::detail
