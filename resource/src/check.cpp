// The resource certificate checker's procedure (SPEC.md MEM-016 to MEM-022;
// RFC 0031 MSP-048): the binding, coverage of every node and edge, each
// node's rule, each edge's steps and arrival, and every discharge.

#include "cppl/resource/check.hpp"

#include "check_support.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/version.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::resource {
namespace {

using detail::Checked;
using detail::refuse;

constexpr std::string_view kModelPrefix = "cppl-model:";

bool lowercase_digest(std::string_view text) {
    if (text.size() != 64) {
        return false;
    }
    for (const char character : text) {
        if ((character < '0' || character > '9') && (character < 'a' || character > 'f')) {
            return false;
        }
    }
    return true;
}

// Whether `goal` is `closure(function, context, owed)`, compared without
// building it.
bool is_closure(const kernel::Proposition& goal, const Function& function, std::span<const kernel::Proposition> context,
                const kernel::Proposition& owed) {
    const kernel::Proposition* at = &goal;
    for (std::size_t index = function.logical.size(); index > 0; --index) {
        const auto* forall = std::get_if<kernel::Forall>(&at->node);
        if (forall == nullptr || !(forall->binder == function.logical[index - 1])) {
            return false;
        }
        at = &*forall->body;
    }
    for (const auto& member : context) {
        const auto* implies = std::get_if<kernel::Implies>(&at->node);
        if (implies == nullptr || !(*implies->premise == member)) {
            return false;
        }
        at = &*implies->conclusion;
    }
    return *at == owed;
}

std::size_t linear_atoms(const ResourceState& state) {
    return state.chunks.size() + state.releases.size() + state.guarded.size() + state.stored.size();
}

std::size_t all_atoms(const NodeState& state) {
    const ResourceState& resources = state.resources;
    return linear_atoms(resources) + resources.provenance.size() + resources.extents.size() + resources.null.size() +
           state.context.size();
}

class Checker {
  public:
    Checker(const Certificate& certificate, const Evidence& evidence, std::span<const Summary> catalog)
        : certificate_(certificate),
          evidence_(evidence),
          catalog_(catalog) {}

    Verdict run() {
        if (auto checked = check(); !checked) {
            Verdict rejected{Assurance::Rejected, {}, std::move(checked.error())};
            rejected.lapse = lapse_;
            return rejected;
        }
        Verdict verdict;
        verdict.assurance = assumptions_.empty() ? Assurance::Checked : Assurance::Conditional;
        verdict.assumptions = std::move(assumptions_);
        return verdict;
    }

  private:
    const Certificate& certificate_;
    const Evidence& evidence_;
    std::span<const Summary> catalog_;
    std::vector<Assumption> assumptions_;
    std::uint64_t work_ = 0;
    // Diagnostics alone: never read by a rule.
    std::optional<Lapse> lapse_;

    Checked<void> spend(std::uint64_t units) {
        work_ += units;
        if (work_ > kMaxWork) {
            return refuse("MEM-021", "checking the certificate exceeds the checker's bound on work");
        }
        return {};
    }

    void assume(Assumption assumption) {
        if (!detail::contains(assumptions_, assumption)) {
            assumptions_.push_back(std::move(assumption));
        }
    }

    Checked<void> check() {
        const Binding& binding = certificate_.binding;
        if (binding.calculus != kResourceCalculusVersion || binding.kernel != kernel::kKernelVersion ||
            binding.core != kernel::kFormalCoreVersion) {
            return refuse("MEM-021", "the certificate was made for calculus " + binding.calculus + ", kernel " +
                                         binding.kernel + " and core " + binding.core + ", not this checker's");
        }
        if (!lowercase_digest(binding.evidence) || binding.evidence != evidence_.digest) {
            return refuse("MEM-021", "the certificate binds evidence other than the evidence it is checked with");
        }
        if (evidence_.context == nullptr) {
            return refuse("MEM-021", "no definitions of the evidence to type the certificate's terms against");
        }
        if (certificate_.functions.size() > kMaxFunctions || certificate_.imports.size() > kMaxFunctions) {
            return refuse("MEM-021", "the certificate has more functions or imports than the checker's bound");
        }
        auto summaries = detail::index_summaries(certificate_);
        if (!summaries) {
            return std::unexpected(std::move(summaries.error()));
        }
        for (const auto& summary : certificate_.imports) {
            if (auto good = detail::summary_well_formed(summary); !good) {
                return good;
            }
            if (auto good = reviewed(summary); !good) {
                return good;
            }
        }
        for (std::uint32_t index = 0; index < certificate_.functions.size(); ++index) {
            const FunctionCertificate& function = certificate_.functions[index];
            if (auto good = check_function(*summaries, function, index); !good) {
                return std::unexpected("function " + function.program.contract.symbol + ": " + good.error());
            }
        }
        return {};
    }

    // A library model is the reviewed catalog's, exactly (RFC 0031 MSP-053).
    Checked<void> reviewed(const Summary& summary) const {
        if (summary.origin != SummaryOrigin::Asserted || !summary.implementation.starts_with(kModelPrefix)) {
            return {};
        }
        for (const auto& model : catalog_) {
            if (model == summary) {
                return {};
            }
        }
        return refuse("MEM-019", "the library model " + summary.implementation + " of " + summary.symbol +
                                     " is not the reviewed catalog's");
    }

    Checked<void> check_function(const detail::SummaryIndex& summaries, const FunctionCertificate& certificate,
                                 std::uint32_t index) {
        const Function& program = certificate.program;
        auto facts = detail::facts_of(program);
        if (!facts) {
            return std::unexpected(std::move(facts.error()));
        }
        if (certificate.nodes.size() != program.nodes.size()) {
            return refuse("MEM-021", "the certificate proves " + std::to_string(certificate.nodes.size()) +
                                         " nodes of " + std::to_string(program.nodes.size()));
        }
        if (auto good = entry(program, certificate.nodes.front().input); !good) {
            return good;
        }
        std::size_t cursor = 0;
        for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
            const NodeProof& proof = certificate.nodes[node];
            if (auto good = spend(all_atoms(proof.input) + proof.discharges.size() + 1); !good) {
                return good;
            }
            auto derived = detail::derive(summaries, *evidence_.context, *facts, node, proof);
            if (!derived) {
                lapse_ = lapse(program, certificate.nodes, node, proof.input);
                if (lapse_) {
                    lapse_->function = index;
                }
                return std::unexpected(std::move(derived.error()));
            }
            const std::string where = "node " + std::to_string(node);
            if (auto good = discharge(program, proof.input.context, derived->owed, proof.discharges, where); !good) {
                return good;
            }
            for (auto& assumption : derived->assumptions) {
                assume(std::move(assumption));
            }
            const auto& edges = program.nodes[node].edges;
            for (std::uint32_t edge = 0; edge < edges.size(); ++edge, ++cursor) {
                if (cursor >= certificate.edges.size() || certificate.edges[cursor].node != node ||
                    certificate.edges[cursor].edge != edge) {
                    return refuse("MEM-021", "the edge proofs do not cover " + where + "'s edge " +
                                                 std::to_string(edge) + " in program order");
                }
                const NodeState& target = certificate.nodes[edges[edge].target].input;
                if (auto good = check_edge(*facts, certificate.edges[cursor], derived->edges[edge], target); !good) {
                    return std::unexpected(where + " edge " + std::to_string(edge) + ": " + good.error());
                }
            }
        }
        if (cursor != certificate.edges.size()) {
            return refuse("MEM-021", "the certificate proves edges the program does not have");
        }
        return {};
    }

    // The entry starts from the contract: its linear resources exactly, and
    // no fact or context member the contract does not state (MEM-020).
    static Checked<void> entry(const Function& program, const NodeState& input) {
        const Summary& contract = program.contract;
        for (const auto& member : input.context) {
            if (!detail::contains(contract.preconditions, member)) {
                return refuse("MEM-020", "the entry assumes what its contract does not require");
            }
        }
        if (!detail::same_linear(input.resources, contract.pre) ||
            !detail::facts_within(input.resources, contract.pre)) {
            return refuse("MEM-019", "the entry holds other than what its contract requires");
        }
        return {};
    }

    Checked<void> check_edge(const detail::FunctionFacts& facts, const EdgeProof& proof, const NodeState& left,
                             const NodeState& target) {
        const Function& program = *facts.function;
        const std::uint64_t atoms = linear_atoms(left.resources) + linear_atoms(target.resources);
        if (auto good = spend(proof.steps.size() + atoms * atoms + target.context.size() * left.context.size() + 1);
            !good) {
            return good;
        }
        if (proof.infeasible) {
            if (!proof.steps.empty()) {
                return refuse("MEM-020", "an infeasible edge states ghost steps");
            }
            const std::vector<kernel::Proposition> owed = {kernel::Proposition::falsity()};
            return discharge(program, left.context, owed, proof.discharges, "its infeasibility");
        }
        auto stepped = detail::apply_steps(facts, left, proof.steps);
        if (!stepped) {
            return std::unexpected(std::move(stepped.error()));
        }
        auto arrival = arrive(stepped->state, target);
        if (!arrival) {
            return std::unexpected(std::move(arrival.error()));
        }
        std::vector<kernel::Proposition> owed = std::move(stepped->owed);
        owed.insert(owed.end(), arrival->begin(), arrival->end());
        return discharge(program, left.context, owed, proof.discharges, "its steps and arrival");
    }

    // Each proposition owed, met by the context or by the evidence (MEM-020).
    Checked<void> discharge(const Function& program, std::span<const kernel::Proposition> context,
                            std::span<const kernel::Proposition> owed, std::span<const Discharge> discharges,
                            std::string_view where) {
        if (discharges.size() != owed.size()) {
            return refuse("MEM-020", std::string(where) + " states " + std::to_string(discharges.size()) +
                                         " discharges for " + std::to_string(owed.size()) + " propositions owed");
        }
        for (std::size_t index = 0; index < owed.size(); ++index) {
            const std::string which = std::string(where) + "'s proposition " + std::to_string(index);
            if (const auto* member = std::get_if<FromContext>(&discharges[index])) {
                if (member->index >= context.size() || !(context[member->index] == owed[index])) {
                    return refuse("MEM-020", which + " is not the context member named");
                }
                continue;
            }
            const auto& named = std::get<FromEvidence>(discharges[index]);
            if (auto good = spend(program.logical.size() + context.size() + 1); !good) {
                return good;
            }
            if (named.obligation >= evidence_.obligations.size()) {
                return refuse("MEM-020", which + " names an evidence obligation the evidence does not have");
            }
            const EvidenceEntry& entry = evidence_.obligations[named.obligation];
            if (!is_closure(entry.goal, program, context, owed[index])) {
                return refuse("MEM-020", which + " is not what evidence obligation " +
                                             std::to_string(named.obligation) + " states");
            }
            if (entry.status == EvidenceEntry::Status::ProvenRelative) {
                for (const auto& premise : entry.premises) {
                    assume(Assumption{Assumption::Kind::RelativeEvidence, premise, program.contract.symbol});
                }
                if (entry.premises.empty()) {
                    return refuse("MEM-022", which + " rests on evidence proven relative to unnamed premises");
                }
            } else if (entry.status != EvidenceEntry::Status::Proven) {
                return refuse("MEM-020", which + " rests on evidence obligation " + std::to_string(named.obligation) +
                                             ", which the kernel did not prove");
            }
        }
        return {};
    }
};

} // namespace

kernel::Proposition closure(const Function& function, std::span<const kernel::Proposition> context,
                            const kernel::Proposition& owed) {
    kernel::Proposition result = owed;
    for (std::size_t index = context.size(); index > 0; --index) {
        result = kernel::Proposition::implication(context[index - 1], std::move(result));
    }
    for (const auto& type : function.logical) {
        result = kernel::Proposition::for_all(type, std::move(result));
    }
    return result;
}

Verdict check(const Certificate& certificate, const Evidence& evidence, std::span<const Summary> catalog) {
    Checker checker(certificate, evidence, catalog);
    return checker.run();
}

std::expected<NodeDerivation, std::string> derive_node(const Certificate& certificate,
                                                       const kernel::Context& definitions, std::size_t function,
                                                       std::uint32_t node, const NodeProof& proof) {
    if (function >= certificate.functions.size()) {
        return refuse("MEM-021", "no such function");
    }
    auto summaries = detail::index_summaries(certificate);
    if (!summaries) {
        return std::unexpected(std::move(summaries.error()));
    }
    auto facts = detail::facts_of(certificate.functions[function].program);
    if (!facts) {
        return std::unexpected(std::move(facts.error()));
    }
    return detail::derive(*summaries, definitions, *facts, node, proof);
}

std::expected<EdgeDerivation, std::string> derive_edge(const Function& function, const NodeState& from,
                                                       std::span<const GhostStep> steps) {
    auto facts = detail::facts_of(function);
    if (!facts) {
        return std::unexpected(std::move(facts.error()));
    }
    return detail::apply_steps(*facts, from, steps);
}

} // namespace cppl::resource
