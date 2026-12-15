#pragma once

#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/vir/module.hpp"

namespace cppl::driver::detail {

diagnostics::Severity convert(clangbridge::Severity severity);
diagnostics::Category convert(clangbridge::Category category);
void explain_member_reference(diagnostics::Diagnostic& converted);
void spell_domains(diagnostics::Diagnostic& converted);
void warn_partial_contracts(const obligations::Program& program, const vir::Module& module,
                            const obligations::TrustClosure& closure, diagnostics::Engine& engine);

} // namespace cppl::driver::detail
