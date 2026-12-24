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
#include "pipeline.hpp"
#include "target.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iterator>
#include <optional>
#include <set>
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

namespace {

// Where a reason names a construct, as the author can find it.
std::string written_at(const source::SourceLocation& location) {
    return location.file + ":" + std::to_string(location.line) + ":" + std::to_string(location.column);
}

std::string proven_for_partial(const std::string& subject) {
    return "the contract of '" + subject + "' is proven for partial correctness only: ";
}

std::string unmeasured(const source::SourceLocation& loop) {
    return "the loop at " + written_at(loop) +
           " states no 'decreases', so it is not shown to terminate (SPEC.md CORRECT-002)";
}

std::string may_not_return(const std::string& callee) {
    return "it calls '" + callee +
           "', whose termination is not established, so the call is not shown to return (SPEC.md CORRECT-005)";
}

constexpr std::string_view kNotEstablished = "its termination is not established (SPEC.md CORRECT-003)";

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
            reasons.push_back(unmeasured(loop));
            diagnostic.notes.push_back(diagnostics::Note{"the loop that states no 'decreases'", loop});
        }
        for (const source::SourceLocation& block : contract->unsafe_regions) {
            reasons.push_back("it passes through the unsafe block at " + written_at(block) +
                              ", which need not return (SPEC.md CORRECT-003)");
            diagnostic.notes.push_back(diagnostics::Note{"the unsafe block, which need not return", block});
        }
        for (const std::size_t callee : contract->partial_callees) {
            if (callee < program.contracts.size()) {
                reasons.push_back(may_not_return(program.contracts[callee].name));
            }
        }
        if (reasons.empty()) {
            reasons.emplace_back(kNotEstablished);
        }
        diagnostic.message = proven_for_partial(claim.subject);
        for (std::size_t index = 0; index < reasons.size(); ++index) {
            diagnostic.message += (index == 0 ? "" : "; ") + reasons[index];
        }
        engine.report(std::move(diagnostic));
    }
}

// SPEC: CORRECT-007
// The contracts that a loop makes partial: one of the function's own that
// states no measure, or one of a function that it calls. A contract that no
// reason is recorded for may be such a one, so it counts: that of another unit
// says that it is partial and not why. An unsafe block does not count: no fact
// is drawn from how the code within it ends.
std::set<std::size_t> partial_by_a_loop(const std::vector<obligations::ContractVerification>& contracts) {
    std::set<std::size_t> by_loop;
    for (std::size_t index = 0; index < contracts.size(); ++index) {
        const obligations::ContractVerification& contract = contracts[index];
        const bool explained = !contract.unsafe_regions.empty() || !contract.partial_callees.empty();
        if (!contract.total && (!contract.unmeasured_loops.empty() || !explained)) {
            by_loop.insert(index);
        }
    }
    for (std::size_t known = 0; known != by_loop.size();) {
        known = by_loop.size();
        for (std::size_t index = 0; index < contracts.size(); ++index) {
            if (std::ranges::any_of(contracts[index].partial_callees,
                                    [&by_loop](std::size_t callee) { return by_loop.contains(callee); })) {
                by_loop.insert(index);
            }
        }
    }
    return by_loop;
}

// The first of those contracts whose function this unit has a body of, and so
// compiles, and that is `wanted`.
template <typename Wanted>
const obligations::ContractVerification* defined_here(const std::vector<obligations::ContractVerification>& contracts,
                                                      const std::set<std::size_t>& by_loop, const Wanted& wanted) {
    const auto found = std::ranges::find_if(by_loop, [&](std::size_t index) {
        const obligations::ContractVerification& contract = contracts[index];
        return !contract.imported.has_value() && !contract.abstract && wanted(contract);
    });
    return found == by_loop.end() ? nullptr : &contracts[*found];
}

// The refusal of a command for `why`, under which a loop that `contract` is
// partial for is taken to end.
diagnostics::Diagnostic taken_to_end(const std::string& why, const obligations::ContractVerification& contract,
                                     const std::vector<obligations::ContractVerification>& contracts,
                                     const std::set<std::size_t>& by_loop, const vir::Module& module) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = diagnostics::Category::UnsupportedSemantics;
    diagnostic.message = why + " (SPEC.md CORRECT-007), and " + proven_for_partial(contract.name);
    if (!contract.unmeasured_loops.empty()) {
        diagnostic.location = contract.unmeasured_loops.front();
        diagnostic.message += unmeasured(diagnostic.location);
        diagnostic.notes.push_back(diagnostics::Note{
            "a 'decreases' from which the loop is shown to end leaves Clang free to assume it", diagnostic.location});
        return diagnostic;
    }
    const auto function = std::ranges::find(module.functions, contract.function, &vir::Function::id);
    if (function != module.functions.end()) {
        diagnostic.location = function->range.begin;
    }
    const auto callee = std::ranges::find_if(contract.partial_callees,
                                             [&by_loop](std::size_t index) { return by_loop.contains(index); });
    diagnostic.message += callee != contract.partial_callees.end() ? may_not_return(contracts[*callee].name)
                                                                   : std::string(kNotEstablished);
    return diagnostic;
}

// SPEC: CORRECT-007
// Whether a contract of a function defined here is partial because of a loop,
// and the refusal of a command under which Clang takes such a loop to end.
bool loops_may_not_end(const PipelineRequest& request, const obligations::Program& program, const vir::Module& module,
                       const clangbridge::TranslationUnit& unit, diagnostics::Engine& engine) {
    const std::set<std::size_t> by_loop = partial_by_a_loop(program.contracts);
    const obligations::ContractVerification* found =
        defined_here(program.contracts, by_loop, [](const obligations::ContractVerification&) { return true; });
    // A unit that is refused already is not compiled, and its contracts may not
    // be proven at all.
    if (found == nullptr || engine.has_errors()) {
        return found != nullptr;
    }
    // A unit that imports a module compiles its inline functions and templates
    // without the text of their contracts, so nothing there tells that a loop
    // may not end. A unit that includes a header has that text: it is analyzed
    // as this one is, and compiled without the assumption where it has to be.
    if (request.emit.module_interface) {
        const obligations::ContractVerification* handed_on =
            defined_here(program.contracts, by_loop, [&unit](const obligations::ContractVerification& contract) {
                const clangbridge::Function* function = unit.find_by_usr(contract.symbol);
                return function == nullptr || function->vague_linkage;
            });
        if (handed_on != nullptr) {
            diagnostics::Diagnostic diagnostic =
                taken_to_end("a unit that imports the module compiles '" + handed_on->name +
                                 "' itself, and Clang lets it return there where a loop does not end",
                             *handed_on, program.contracts, by_loop, module);
            diagnostic.notes.push_back(diagnostics::Note{
                "a function that is neither inline nor a template is compiled here alone, without that assumption",
                {}});
            engine.report(std::move(diagnostic));
            return true;
        }
    }
    const std::expected<std::optional<std::string>, std::string> assumed =
        assumed_end_of_loops(request.clang, request.clang_arguments, request.language);
    if (!assumed) {
        engine.report(taken_to_end(assumed.error(), *found, program.contracts, by_loop, module));
        return true;
    }
    if (const std::optional<std::string>& option = *assumed; option.has_value()) {
        engine.report(taken_to_end("with '" + *option + "' Clang lets the program return where a loop does not end",
                                   *found, program.contracts, by_loop, module));
    }
    return true;
}

} // namespace

void settle_partial_contracts(const PipelineRequest& request, const obligations::Program& program,
                              const vir::Module& module, const clangbridge::TranslationUnit& unit,
                              PipelineOutcome& outcome, diagnostics::Engine& engine) {
    warn_partial_contracts(program, module, outcome.counters.closure, engine);
    outcome.loops_may_not_end = loops_may_not_end(request, program, module, unit, engine);
}

// SPEC: TUBOUND-004, ABI-001
std::string abi_difference(const clangbridge::Function* verified, const clangbridge::Function* erased) {
    if (verified == nullptr || erased == nullptr) {
        return ": it is not found in the erased text";
    }
    if (verified->linkage_name != erased->linkage_name) {
        return ": its symbol is '" + verified->linkage_name + "', and '" + erased->linkage_name +
               "' in the erased text";
    }
    if (!verified->abi_snapshot || !erased->abi_snapshot) {
        return ": the layout of a type it takes or returns cannot be read";
    }
    const auto [left, right] = std::ranges::mismatch(*verified->abi_snapshot, *erased->abi_snapshot);
    const auto observed = [](const std::vector<std::string>& snapshot, auto at) {
        return at == snapshot.end() ? std::string("nothing") : "'" + *at + "'";
    };
    // What precedes the difference says what it is of.
    const std::string after =
        left == verified->abi_snapshot->begin() ? std::string() : " after '" + *std::prev(left) + "'";
    return ": Clang reads " + observed(*verified->abi_snapshot, left) + after + ", and " +
           observed(*erased->abi_snapshot, right) + " in the erased text";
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
