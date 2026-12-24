#include "pipeline_diagnostics.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/module.hpp"

#include <algorithm>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iterator>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

// A file the preprocessor read, as it is on disk, so tokens can be given the
// columns their author wrote them at rather than the preprocessor's.
std::optional<std::string> written_text(const std::string& path) {
    // Reading a pipe a second time can block and cannot recover its input.
    std::error_code error;
    if (!std::filesystem::is_regular_file(path, error))
        return std::nullopt;
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        return std::nullopt;
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

diagnostics::Severity convert(clangbridge::Severity severity) {
    switch (severity) {
        case clangbridge::Severity::Note:
            return diagnostics::Severity::Note;
        case clangbridge::Severity::Warning:
            return diagnostics::Severity::Warning;
        case clangbridge::Severity::Error:
        case clangbridge::Severity::Fatal:
            return diagnostics::Severity::Error;
    }
    return diagnostics::Severity::Error;
}

// What the bridge says a diagnostic reports. Only Clang's own diagnostics are
// C++ errors; a refusal of C++ that Clang accepted keeps the category the
// bridge gave it (ARCHITECTURE.md 74, 75).
diagnostics::Category convert(clangbridge::Category category) {
    switch (category) {
        case clangbridge::Category::CppSemantic:
            return diagnostics::Category::CppSemantic;
        case clangbridge::Category::UnsupportedSemantics:
            return diagnostics::Category::UnsupportedSemantics;
        case clangbridge::Category::Elaboration:
            return diagnostics::Category::Elaboration;
        case clangbridge::Category::Internal:
            return diagnostics::Category::Internal;
    }
    return diagnostics::Category::Internal;
}

// Where a reason names a construct, as the author can find it.
static std::string written_at(const source::SourceLocation& location) {
    return location.file + ":" + std::to_string(location.line) + ":" + std::to_string(location.column);
}

// Warns at each contract proven for partial correctness only (SPEC.md
// CORRECT-001 to CORRECT-003). A build that succeeds would otherwise leave it to
// the trust report alone to say that such a contract holds only if the
// function returns.
//
// The contracts warned about are the claims the trust report lists as partial
// (CORRECT-006), and the reasons named are those `settle_totality` decided
// that from, so the warning and the report cannot disagree. It is a warning:
// it changes no verdict, no status and no exit code. A function whose
// `decreases` asks that it terminate is not warned about, since not being
// total already refuses it (TERMINATION-006).
void warn_partial_contracts(const obligations::Program& program, const vir::Module& module,
                            const obligations::TrustClosure& closure, diagnostics::Engine& engine) {
    for (const obligations::ClaimClosure& claim : closure.claims) {
        if (claim.kind != obligations::ClaimKind::Contract || claim.total) {
            continue;
        }
        const auto contract =
            std::ranges::find_if(program.contracts, [&claim](const obligations::ContractVerification& candidate) {
                return !candidate.imported.has_value() && candidate.symbol == claim.symbol &&
                       candidate.name == claim.subject;
            });
        if (contract == program.contracts.end()) {
            continue;
        }
        const auto function = std::ranges::find(module.functions, contract->function, &vir::Function::id);
        if (function != module.functions.end() && function->contract.has_value() &&
            !function->contract->measures.empty()) {
            continue;
        }

        diagnostics::Diagnostic diagnostic;
        diagnostic.severity = diagnostics::Severity::Warning;
        diagnostic.category = diagnostics::Category::PartialCorrectness;
        diagnostic.location = function != module.functions.end() ? function->range.begin : claim.location;
        std::vector<std::string> reasons;
        for (const source::SourceLocation& loop : contract->unmeasured_loops) {
            reasons.push_back("the loop at " + written_at(loop) +
                              " states no 'decreases', so it is not shown to terminate (SPEC.md CORRECT-002)");
            diagnostic.notes.push_back(diagnostics::Note{"the loop that states no 'decreases'", loop});
        }
        for (const source::SourceLocation& block : contract->unsafe_regions) {
            reasons.push_back("it passes through the unsafe block at " + written_at(block) +
                              ", which need not return (SPEC.md CORRECT-003)");
            diagnostic.notes.push_back(diagnostics::Note{"the unsafe block, which need not return", block});
        }
        for (const std::size_t callee : contract->partial_callees) {
            if (callee < program.contracts.size()) {
                reasons.push_back("it calls '" + program.contracts[callee].name +
                                  "', whose termination is not established, so the call is not shown to return "
                                  "(SPEC.md CORRECT-005)");
            }
        }
        if (reasons.empty()) {
            reasons.emplace_back("its termination is not established (SPEC.md CORRECT-003)");
        }
        diagnostic.message = "the contract of '" + claim.subject + "' is proven for partial correctness only: ";
        for (std::size_t index = 0; index < reasons.size(); ++index) {
            diagnostic.message += (index == 0 ? "" : "; ") + reasons[index];
        }
        engine.report(std::move(diagnostic));
    }
}

// SPEC: SCHEMA-100, LAW-007
// The first is named and the others are counted. No other unit has the laws of
// a source file with their proofs, as every unit that includes a header has its
// laws.
std::string omitted_laws(const std::vector<obligations::LeftOutLaw>& omitted, std::string_view where) {
    const auto first = std::ranges::find_if(omitted, &obligations::LeftOutLaw::own);
    if (first == omitted.end()) {
        return {};
    }
    const auto others = std::count_if(std::next(first), omitted.end(), [](const auto& law) { return law.own; });
    return "the verification interface leaves out the law '" + artifact::displayed(first->name) + "'" +
           (others == 0 ? std::string{} : " and " + std::to_string(others) + " more of " + std::string(where)) + ": " +
           artifact::law_bounds();
}

// The unit itself is verified: what is refused is each unit that states such a
// law without a proof.
void warn_omitted_laws(const std::vector<obligations::LeftOutLaw>& omitted, diagnostics::Engine& engine) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.message = omitted_laws(omitted, "this file");
    if (diagnostic.message.empty()) {
        return;
    }
    diagnostic.severity = diagnostics::Severity::Warning;
    diagnostic.category = diagnostics::Category::VerificationInterface;
    diagnostic.location = std::ranges::find_if(omitted, &obligations::LeftOutLaw::own)->location;
    diagnostic.notes.push_back(diagnostics::Note{std::string(kOmittedLawNote), diagnostic.location});
    engine.report(std::move(diagnostic));
}

} // namespace cppl::driver::detail
