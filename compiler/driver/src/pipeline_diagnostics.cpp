#include "pipeline_diagnostics.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/module.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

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

// A parenthesized `a -> b` with a name on each side is C++ member access in a
// specification too (GRAMMAR.md 29, SPEC.md FORALL-002), which Clang refuses
// where `a` is not a pointer. Where an implication was meant, the diagnostic
// says how to write one there.
void explain_member_reference(diagnostics::Diagnostic& converted) {
    if (converted.category == diagnostics::Category::CppSemantic &&
        converted.message.starts_with("member reference type '") && converted.message.ends_with("' is not a pointer")) {
        converted.notes.push_back(diagnostics::Note{
            "in a contract or a loop invariant, a parenthesized 'a -> b' with a name on each side keeps its C++ "
            "meaning, member access (GRAMMAR.md 29); an implication there is written with a comparison on a side, "
            "'(a -> b == true)', or as '!a || b'",
            converted.location});
    }
}

// Render analysis-only nominal declarations using their source spelling.
// Clang may print the fully qualified name or the imported alias, including
// nested template arguments. Neither spelling is part of the runtime ABI.
void spell_domains(diagnostics::Diagnostic& converted) {
    // A Law declared in a class is a member of it under a name of its own
    // (frontend `kClassLawWord`), which the author knows by the Law's.
    constexpr std::string_view class_law = "__cppl_law_";
    for (std::size_t at = converted.message.find(class_law); at != std::string::npos;
         at = converted.message.find(class_law, at)) {
        converted.message.erase(at, class_law.size());
    }
    for (std::size_t at = converted.message.find("$math::"); at != std::string::npos;
         at = converted.message.find("$math::", at)) {
        converted.message.erase(at, std::string_view{"$math::"}.size());
    }
    for (std::size_t at = converted.message.find('$'); at != std::string::npos;
         at = converted.message.find('$', at + 1)) {
        const char next = at + 1 < converted.message.size() ? converted.message[at + 1] : '\0';
        if (next == 'Z' || next == 'N' || converted.message.compare(at, 4, "$Seq") == 0 ||
            converted.message.compare(at, 4, "$Set") == 0 || converted.message.compare(at, 4, "$Map") == 0) {
            converted.message[at] = '@';
        } else if (converted.message.compare(at, 3, "$ol") == 0) {
            converted.message.replace(at, 3, "old");
        }
    }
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

} // namespace cppl::driver::detail
