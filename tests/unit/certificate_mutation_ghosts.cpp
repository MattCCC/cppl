// Ghosts forged into the terms the execution evaluates (SPEC.md MEM-019,
// MEM-020; formal/rocq/ResourceErasure.v `op_ghost_free`).
//
// The cases are certificates of functions with a ghost parameter that the
// checker accepts (resource_erasure_support.hpp): one whose ghost only its
// precondition mentions, beside the checked callee it calls, and one whose
// ghost bounds its pointer parameter's footprint, beside a caller that
// instantiates it by a ghost of its own. Each case passes first through every
// mutant family the other cases pass through, and then, in each term the
// execution evaluates -- an assignment's value, a branch's condition, an
// acquisition's leaves, an offset's index, a call's arguments, a return's
// results -- each variable is replaced by each ghost of its type, and a term
// with no variable by the ghost itself. The mutant certificate is the one a
// producer makes for the changed program with its ghosts made logical
// parameters, which the checker would accept but for the ghost rule; where
// none can be made, the case's own proofs are left as they are. Every mutant
// must be rejected, and by MEM-020.

#include "certificate_mutation_test_support.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_erasure_support.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;
using certificate_mutation::Case;
using certificate_mutation::Tally;
using resource_erasure::Instantiations;

struct Document {
    std::string name;
    std::vector<resource::Function> functions;
    std::vector<Instantiations> calls; // one for each function
};

// The certificate of every function of `document`, the one at `erased`
// certified with its ghosts made logical parameters.
std::optional<Case> made(const Document& document, std::optional<std::size_t> erased) {
    Case result;
    result.name = document.name;
    result.certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), "c++23 x86_64", certificate_mutation::digest()};
    resource_erasure::Producer producer{result.certificate, *result.definitions, result.obligations, {}};
    for (std::size_t index = 0; index < document.functions.size(); ++index) {
        const bool produced = erased == index
                                  ? producer.produce_erased(document.functions[index], document.calls[index])
                                  : producer.produce(document.functions[index], document.calls[index]);
        if (!produced) {
            return std::nullopt;
        }
    }
    return result;
}

std::vector<Document> documents() {
    return {
        Document{"a ghost in a precondition, beside a checked callee",
                 {resource_erasure::identity(), resource_erasure::ghosted()},
                 {{}, resource_erasure::ghosted_calls()}},
        Document{"a ghost bounding a pointer parameter, instantiated by a caller's ghost",
                 {resource_erasure::guarded_by_ghost(), resource_erasure::passes_its_ghost()},
                 {{}, resource_erasure::passes_its_ghost_calls()}},
    };
}

// A term the execution evaluates, or a condition it decides.
struct Evaluated {
    std::string what;
    kernel::Term* term = nullptr;
    kernel::Proposition* condition = nullptr;
};

std::vector<Evaluated> evaluated(resource::Operation& operation) {
    std::vector<Evaluated> found;
    if (auto* assign = std::get_if<resource::Assign>(&operation)) {
        found.push_back(Evaluated{"value", &assign->value});
    } else if (auto* branch = std::get_if<resource::Branch>(&operation)) {
        found.push_back(Evaluated{"condition", nullptr, &branch->condition});
    } else if (auto* acquire = std::get_if<resource::Acquire>(&operation)) {
        found.push_back(Evaluated{"leaves", &acquire->leaves});
    } else if (auto* offset = std::get_if<resource::Offset>(&operation)) {
        found.push_back(Evaluated{"index", &offset->index});
    } else if (auto* call = std::get_if<resource::Call>(&operation)) {
        for (std::size_t index = 0; index < call->logical.size(); ++index) {
            found.push_back(Evaluated{"argument " + std::to_string(index), &call->logical[index]});
        }
    } else if (auto* exit = std::get_if<resource::Return>(&operation)) {
        for (std::size_t index = 0; index < exit->logical_results.size(); ++index) {
            found.push_back(Evaluated{"result " + std::to_string(index), &exit->logical_results[index]});
        }
    }
    return found;
}

std::vector<kernel::Term>* arguments(kernel::Term& term) {
    if (auto* call = std::get_if<kernel::Call>(&term.node)) {
        return &call->arguments;
    }
    if (auto* primitive = std::get_if<kernel::Prim>(&term.node)) {
        return &primitive->arguments;
    }
    if (auto* projection = std::get_if<kernel::Projection>(&term.node)) {
        return &projection->arguments;
    }
    if (auto* element = std::get_if<kernel::Element>(&term.node)) {
        return &element->arguments;
    }
    if (auto* floating = std::get_if<kernel::FloatPrim>(&term.node)) {
        return &floating->arguments;
    }
    return nullptr;
}

// Every variable `from` of `term` made `to`, or, with `from` unset, the
// variables of `term` listed in `found`. Terms bind nothing.
void variables(kernel::Term& term, std::optional<std::uint32_t> from, std::uint32_t to,
               std::vector<std::uint32_t>& found) {
    if (auto* variable = std::get_if<kernel::Var>(&term.node)) {
        if (!from) {
            if (std::find(found.begin(), found.end(), variable->index.value) == found.end()) {
                found.push_back(variable->index.value);
            }
        } else if (variable->index.value == *from) {
            variable->index.value = to;
        }
        return;
    }
    if (auto* children = arguments(term)) {
        for (auto& child : *children) {
            variables(child, from, to, found);
        }
    }
}

// The same over a condition's equation; a condition of another form is
// replaced whole.
void variables(Evaluated& site, std::optional<std::uint32_t> from, std::uint32_t to,
               std::vector<std::uint32_t>& found) {
    if (site.term != nullptr) {
        variables(*site.term, from, to, found);
    } else if (auto* equation = std::get_if<kernel::Eq>(&site.condition->node)) {
        variables(equation->lhs, from, to, found);
        variables(equation->rhs, from, to, found);
    }
}

void put_ghosted(const Case& base, const Document& document, std::size_t function, const resource::Function& mutant,
                 const std::string& what, Tally& tally) {
    Document changed = document;
    changed.functions[function] = mutant;
    std::optional<Case> forged = made(changed, function);
    resource::Certificate stale = base.certificate;
    stale.functions[function].program = mutant;
    const Case& against = forged ? *forged : base;
    const resource::Certificate& certificate = forged ? forged->certificate : stale;
    const auto& obligations = forged ? forged->obligations : base.obligations;
    ++tally.mutants;
    const resource::Verdict verdict = certificate_mutation::check(against, certificate, obligations);
    if (verdict.assurance != resource::Assurance::Rejected || verdict.refusal.find("MEM-020") == std::string::npos) {
        tally.accepted.push_back(base.name + ": " + what + (forged ? "" : " (proofs as made)") + ": " +
                                 verdict.refusal);
    }
}

void mutate_ghosts(const Case& base, const Document& document, Tally& tally) {
    for (std::size_t function = 0; function < document.functions.size(); ++function) {
        const resource::Function& program = document.functions[function];
        const auto first = static_cast<std::uint32_t>(program.contract.logical_parameters.size());
        const auto end = first + static_cast<std::uint32_t>(program.contract.ghost_parameters.size());
        for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
            resource::Function probe = program;
            const std::size_t sites = evaluated(probe.nodes[node].operation).size();
            for (std::size_t site = 0; site < sites; ++site) {
                for (std::uint32_t ghost = first; ghost < end; ++ghost) {
                    const std::string at = program.contract.symbol + " node " + std::to_string(node) + " ";
                    std::vector<std::uint32_t> found;
                    Evaluated probed = evaluated(probe.nodes[node].operation)[site];
                    variables(probed, std::nullopt, 0, found);
                    std::erase_if(found, [&](std::uint32_t variable) {
                        return (variable >= first && variable < end) ||
                               !(program.logical[variable] == program.logical[ghost]);
                    });
                    for (const auto variable : found) {
                        resource::Function mutant = program;
                        Evaluated changed = evaluated(mutant.nodes[node].operation)[site];
                        std::vector<std::uint32_t> unused;
                        variables(changed, variable, ghost, unused);
                        put_ghosted(base, document, function, mutant,
                                    at + changed.what + ": variable " + std::to_string(variable) + " made ghost " +
                                        std::to_string(ghost),
                                    tally);
                    }
                    if (found.empty()) {
                        resource::Function mutant = program;
                        Evaluated changed = evaluated(mutant.nodes[node].operation)[site];
                        const auto ghost_term = kernel::Term::variable(kernel::VarIndex{ghost});
                        if (changed.term != nullptr) {
                            *changed.term = ghost_term;
                        } else {
                            *changed.condition =
                                kernel::Proposition::equality(program.logical[ghost], ghost_term, ghost_term);
                        }
                        put_ghosted(base, document, function, mutant,
                                    at + changed.what + " made ghost " + std::to_string(ghost), tally);
                    }
                }
            }
        }
    }
}

} // namespace

// SPEC: MEM-017, MEM-019, MEM-020, MEM-021, MEM-022
CPPL_TEST(every_ghost_forged_into_a_term_the_execution_evaluates_is_rejected) {
    for (const Document& document : documents()) {
        const std::optional<Case> base = made(document, std::nullopt);
        if (!base) {
            cppl::testing::fail(__FILE__, __LINE__, document.name + " has no certificate");
            continue;
        }
        const resource::Verdict verdict = certificate_mutation::check(*base, base->certificate, base->obligations);
        if (verdict.assurance != resource::Assurance::Checked) {
            cppl::testing::fail(__FILE__, __LINE__, base->name + " is not checked: " + verdict.refusal);
            continue;
        }
        Tally tally;
        certificate_mutation::mutate_nodes(*base, tally);
        certificate_mutation::mutate_edges(*base, tally);
        certificate_mutation::mutate_identities(*base, tally);
        certificate_mutation::mutate_text(*base, tally);
        const std::size_t common = tally.mutants;
        mutate_ghosts(*base, document, tally);
        std::cout << "     " << base->name << ": " << tally.mutants << " mutants rejected, " << tally.mutants - common
                  << " of them ghosts forged";
        for (const auto& [reason, count] : tally.skipped) {
            std::cout << "; " << count << " skipped as " << reason;
        }
        std::cout << '\n';
        if (tally.mutants == common) {
            cppl::testing::fail(__FILE__, __LINE__, base->name + " has no ghost mutant");
        }
        for (const auto& what : tally.accepted) {
            cppl::testing::fail(__FILE__, __LINE__, "not rejected: " + what);
        }
    }
}
