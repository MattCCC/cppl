#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"

#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {

std::optional<std::string> written_text(const std::string& path);

diagnostics::Severity convert(clangbridge::Severity severity);
diagnostics::Category convert(clangbridge::Category category);
void warn_partial_contracts(const obligations::Program& program, const vir::Module& module,
                            const obligations::TrustClosure& closure, diagnostics::Engine& engine);
void warn_omitted_laws(const std::vector<obligations::LeftOutLaw>& omitted, diagnostics::Engine& engine);

} // namespace cppl::driver::detail
