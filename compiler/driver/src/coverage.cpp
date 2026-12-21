#include "coverage.hpp"

#include "cppl/driver/coverage.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <tuple>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::driver {

const char* describe(CoverageKind kind) {
    switch (kind) {
        case CoverageKind::Enumerator:
            return "enumerator";
        case CoverageKind::Field:
            return "field";
        case CoverageKind::Function:
            return "function";
    }
    return "enumerator";
}

const char* describe(CoverageLink link) {
    switch (link) {
        case CoverageLink::Named:
            return "named";
        case CoverageLink::EveryValue:
            return "every-value";
        case CoverageLink::Contract:
            return "contract";
        case CoverageLink::Arm:
            return "arm";
        case CoverageLink::RuledOut:
            return "ruled-out";
    }
    return "named";
}

} // namespace cppl::driver

namespace cppl::driver::detail {

namespace {

// The walk below reaches every operand of every alternative through the four
// members a VIR node keeps them in. An alternative added with operands of
// another name would be skipped, and an entry it names reported as not
// referenced, so adding one must stop here first (AGENTS.md 7).
static_assert(std::variant_size_v<decltype(vir::Expr::node)> == 31,
              "a VIR expression alternative was added or removed: check that coverage.cpp's walk reaches its operands");

template <typename Visit> void walk(const vir::Expr& expression, const Visit& visit) {
    visit(expression);
    std::visit(
        [&visit](const auto& node) {
            using Node = std::remove_cvref_t<decltype(node)>;
            const auto each = [&visit](const std::vector<vir::Expr>& children) {
                for (const vir::Expr& child : children) {
                    walk(child, visit);
                }
            };
            if constexpr (requires { node.operands; }) {
                each(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                each(node.arguments);
            }
            if constexpr (requires { node.body; }) {
                each(node.body);
            }
            if constexpr (std::is_same_v<Node, vir::ElementBound>) {
                each(node.extent);
            }
        },
        expression.node);
}

bool is_enumeration(const vir::Representation& representation) {
    return representation.kind == source::RepresentationKind::ScopedEnum && representation.is_known() &&
           !representation.enumerators.empty();
}

std::string qualified(const vir::Representation& owner, const std::string& name) {
    return name.find("::") != std::string::npos || owner.name.empty() ? name : owner.name + "::" + name;
}

// Which entry each enumerator value, record member and function is, made the
// first time a claim or a verified signature uses its type.
class Entries {
  public:
    // Every enumeration and record `type` reaches through its members.
    void add_type(const vir::Type& type, unsigned depth = 0) {
        if (depth > 16) {
            return;
        }
        const vir::Representation& representation = type.representation;
        if (is_enumeration(representation)) {
            enumeration(representation);
        } else if (representation.kind == source::RepresentationKind::Record && representation.is_known()) {
            record(type);
        }
        if (const auto* value = std::get_if<vir::ValueType>(&type.node)) {
            for (const vir::Type& member : value->projections) {
                add_type(member, depth + 1);
            }
        }
    }

    // The case an enumerator of `owner` with `value` names.
    std::optional<std::size_t> enumerator(const vir::Representation& owner, std::int64_t value) {
        if (!is_enumeration(owner)) {
            return std::nullopt;
        }
        enumeration(owner);
        const auto found = cases_.find({owner.identity, value});
        return found == cases_.end() ? std::nullopt : std::optional(found->second);
    }

    // The case an arm labelled `label` of a split over `owner` proves.
    std::optional<std::size_t> labelled(const vir::Representation& owner, const std::string& label) {
        if (!is_enumeration(owner)) {
            return std::nullopt;
        }
        for (const vir::Enumerator& enumerator : owner.enumerators) {
            if (enumerator.name == label || qualified(owner, enumerator.name) == label ||
                qualified(owner, label) == qualified(owner, enumerator.name)) {
                return this->enumerator(owner, enumerator.value);
            }
        }
        return std::nullopt;
    }

    // The member `index` of a record of type `type` reads.
    std::optional<std::size_t> field(const vir::Type& type, std::uint32_t index) {
        if (type.representation.kind != source::RepresentationKind::Record || !type.representation.is_known()) {
            return std::nullopt;
        }
        record(type);
        const auto found = fields_.find({type.representation.identity, index});
        return found == fields_.end() ? std::nullopt : std::optional(found->second);
    }

    // The function this unit verifies that `callee` resolves to.
    std::optional<std::size_t> function(const vir::SymbolId& callee) {
        const auto found = functions_.find(callee.usr);
        return found == functions_.end() ? std::nullopt : std::optional(found->second);
    }

    std::size_t add_function(const vir::Function& function) {
        const auto [found, added] = functions_.try_emplace(function.symbol.usr, entries_.size());
        if (added) {
            CoverageEntry entry;
            entry.kind = CoverageKind::Function;
            entry.name = function.qualified_name;
            entry.declaration = function.range.begin;
            entry.exported = function.external_linkage;
            entries_.push_back(std::move(entry));
        }
        return found->second;
    }

    CoverageEntry& operator[](std::size_t index) {
        return entries_[index];
    }

    // Enumerators and fields by owner, then functions in the unit's order.
    [[nodiscard]] std::vector<CoverageEntry> take() && {
        std::vector<std::size_t> order(entries_.size());
        for (std::size_t index = 0; index < order.size(); ++index) {
            order[index] = index;
        }
        std::ranges::stable_sort(order, [this](std::size_t left, std::size_t right) {
            const CoverageEntry& a = entries_[left];
            const CoverageEntry& b = entries_[right];
            const bool a_function = a.kind == CoverageKind::Function;
            const bool b_function = b.kind == CoverageKind::Function;
            if (a_function || b_function) {
                return !a_function && b_function;
            }
            return a.owner < b.owner;
        });
        std::vector<CoverageEntry> sorted;
        sorted.reserve(order.size());
        for (const std::size_t index : order) {
            sorted.push_back(std::move(entries_[index]));
        }
        return sorted;
    }

  private:
    void enumeration(const vir::Representation& owner) {
        if (!enumerations_.insert(owner.identity).second) {
            return;
        }
        for (const vir::Enumerator& enumerator : owner.enumerators) {
            const auto [found, added] = cases_.try_emplace({owner.identity, enumerator.value}, entries_.size());
            if (!added) {
                entries_[found->second].aliases.push_back(qualified(owner, enumerator.name));
                continue;
            }
            CoverageEntry entry;
            entry.kind = CoverageKind::Enumerator;
            entry.owner = owner.name;
            entry.name = qualified(owner, enumerator.name);
            entries_.push_back(std::move(entry));
        }
    }

    // A record's members are its projections, in order. Where the recorded
    // members do not line up with them one to one, no member of it is an
    // entry: naming the wrong field would be worse than naming none.
    void record(const vir::Type& type) {
        const vir::Representation& owner = type.representation;
        if (!records_.insert(owner.identity).second) {
            return;
        }
        const auto* value = std::get_if<vir::ValueType>(&type.node);
        if (value == nullptr || value->projections.size() != owner.components.size()) {
            return;
        }
        for (std::uint32_t index = 0; index < owner.components.size(); ++index) {
            const source::Component& component = owner.components[index];
            fields_.emplace(std::pair{owner.identity, index}, entries_.size());
            CoverageEntry entry;
            entry.kind = CoverageKind::Field;
            entry.owner = owner.name;
            entry.name = qualified(owner, component.name);
            entry.declaration = component.declaration;
            entries_.push_back(std::move(entry));
        }
    }

    std::vector<CoverageEntry> entries_;
    std::set<std::string> enumerations_;
    std::set<std::string> records_;
    std::map<std::pair<std::string, std::int64_t>, std::size_t> cases_;
    std::map<std::pair<std::string, std::uint32_t>, std::size_t> fields_;
    std::map<std::string, std::size_t> functions_;
};

class Builder {
  public:
    Builder(const obligations::Program& program, const vir::Module& module,
            const std::vector<obligations::ObligationResult>& results, const obligations::TrustClosure& closure)
        : program_(program),
          module_(module),
          results_(results),
          closure_(closure) {}

    LawCoverage build() && {
        for (const vir::Function& function : module_.functions) {
            if (!function.defined_elsewhere) {
                entries_.add_function(function);
            }
        }
        std::map<std::uint32_t, std::size_t> laws;
        for (const vir::Law& law : module_.laws) {
            laws.emplace(law.id.value, add_law(law));
        }
        for (const vir::Proof& proof : module_.proofs) {
            add_proof(proof, laws);
        }
        for (const vir::Function& function : module_.functions) {
            if (!function.defined_elsewhere && function.contract.has_value()) {
                add_contract(function, *function.contract);
            }
        }
        coverage_.entries = std::move(entries_).take();
        return std::move(coverage_);
    }

  private:
    std::size_t claim(obligations::ClaimKind kind, std::string subject, source::SourceLocation location,
                      std::optional<obligations::Status> status) {
        coverage_.claims.push_back(CoverageClaim{kind, std::move(subject), std::move(location), status});
        return coverage_.claims.size() - 1;
    }

    [[nodiscard]] bool proven(std::size_t claim) const {
        return coverage_.claims[claim].status == obligations::Status::Proven;
    }

    // What became of the obligation `matches` selects, if one was generated.
    template <typename Matches> std::optional<obligations::Status> verdict(const Matches& matches) const {
        for (const obligations::ObligationResult& result : results_) {
            if (matches(result.obligation)) {
                return result.verdict.status();
            }
        }
        return std::nullopt;
    }

    void use(std::size_t entry, std::vector<CoverageUse> CoverageEntry::* list, CoverageUse added) {
        std::vector<CoverageUse>& uses = entries_[entry].*list;
        if (std::ranges::none_of(uses, [&added](const CoverageUse& existing) {
                return existing.claim == added.claim && existing.link == added.link;
            })) {
            uses.push_back(std::move(added));
        }
    }

    // Every entry `expression` names is referenced by `claim`, and constrained
    // by it too when it is a statement of a proven claim.
    void names(const vir::Expr& expression, std::size_t claim, bool statement) {
        walk(expression, [&](const vir::Expr& node) {
            entries_.add_type(node.type);
            std::optional<std::size_t> entry;
            if (const auto* literal = std::get_if<vir::IntLiteral>(&node.node)) {
                entry = entries_.enumerator(node.type.representation, literal->value);
            } else if (const auto* projection = std::get_if<vir::Projection>(&node.node)) {
                if (!projection->operands.empty()) {
                    entry = entries_.field(projection->operands.front().type, projection->index);
                }
            } else if (const auto* call = std::get_if<vir::Call>(&node.node)) {
                if (!call->library.has_value() && !call->validation.has_value()) {
                    entry = entries_.function(call->callee);
                }
            } else if (const auto* split = std::get_if<vir::CaseSplit>(&node.node)) {
                arms(*split, node, claim);
            }
            if (!entry.has_value()) {
                return;
            }
            const CoverageUse found{claim, CoverageLink::Named, node.provenance.range.begin};
            use(*entry, &CoverageEntry::referenced, found);
            if (statement && proven(claim)) {
                use(*entry, &CoverageEntry::constrained, found);
            }
        });
    }

    // A split on a verified body's path: each arm exercises its state.
    void arms(const vir::CaseSplit& split, const vir::Expr& node, std::size_t claim) {
        if (split.operands.empty()) {
            return;
        }
        const vir::Representation& owner = split.operands.front().type.representation;
        // Each arm's continuation follows the subject and the discriminators;
        // an omitted case continues as the contradiction that rules it out.
        const std::size_t first = 1 + std::size_t{split.discriminators};
        for (std::size_t index = 0; index < split.arms.size(); ++index) {
            const vir::CaseSplit::Arm& arm = split.arms[index];
            const std::optional<std::size_t> entry = entries_.labelled(owner, arm.label);
            if (!entry.has_value()) {
                continue;
            }
            const vir::PathContradiction* contradiction =
                first + index < split.operands.size()
                    ? std::get_if<vir::PathContradiction>(&split.operands[first + index].node)
                    : nullptr;
            const bool omitted = contradiction != nullptr && contradiction->omitted.has_value();
            const source::SourceLocation at = arm.location.file.empty() ? node.provenance.range.begin : arm.location;
            use(*entry, &CoverageEntry::exercised,
                CoverageUse{claim, omitted ? CoverageLink::RuledOut : CoverageLink::Arm, at});
        }
    }

    // A conclusion stated for every value of a parameter of an enumeration
    // type holds in each of its cases. Where a premise mentions the parameter,
    // it holds only of the values the premise admits, which this does not
    // decide, so it is no claim about every case.
    void every_value(const std::vector<vir::Parameter>& parameters, const std::vector<const vir::Expr*>& premises,
                     const vir::Expr& conclusion, std::size_t claim) {
        if (!proven(claim)) {
            return;
        }
        const auto referenced = [](const vir::Expr& expression, std::set<std::uint32_t>& into) {
            walk(expression, [&into](const vir::Expr& node) {
                if (const auto* reference = std::get_if<vir::ParameterRef>(&node.node)) {
                    into.insert(reference->parameter);
                }
            });
        };
        std::set<std::uint32_t> used;
        std::set<std::uint32_t> restricted;
        referenced(conclusion, used);
        for (const vir::Expr* premise : premises) {
            referenced(*premise, restricted);
        }
        for (const std::uint32_t index : used) {
            if (index >= parameters.size() || restricted.contains(index) ||
                !is_enumeration(parameters[index].type.representation)) {
                continue;
            }
            const vir::Representation& owner = parameters[index].type.representation;
            for (const vir::Enumerator& enumerator : owner.enumerators) {
                if (const std::optional<std::size_t> entry = entries_.enumerator(owner, enumerator.value)) {
                    use(*entry, &CoverageEntry::constrained,
                        CoverageUse{claim, CoverageLink::EveryValue, coverage_.claims[claim].location});
                }
            }
        }
    }

    void steps(const std::vector<vir::ProofStep>& written, std::size_t claim) {
        for (const vir::ProofStep& step : written) {
            std::visit([&](const auto& node) { this->step(node, claim); }, step.node);
        }
    }

    void step(const vir::ReflexivityStep&, std::size_t) {}
    void step(const vir::AssumeStep& node, std::size_t claim) {
        names(node.proposition, claim, false);
    }
    template <typename Step>
        requires requires(const Step& node) { node.evidence.name; }
    void step(const Step& node, std::size_t claim) {
        for (const vir::Expr& argument : node.arguments) {
            names(argument, claim, false);
        }
    }
    void step(const vir::CasesStep& node, std::size_t claim) {
        names(node.subject, claim, false);
        for (const vir::CaseArm& arm : node.arms) {
            if (const std::optional<std::size_t> entry =
                    entries_.labelled(node.subject.type.representation, arm.label)) {
                use(*entry, &CoverageEntry::exercised,
                    CoverageUse{claim, arm.omitted ? CoverageLink::RuledOut : CoverageLink::Arm, arm.location});
            }
            steps(arm.steps, claim);
        }
    }
    void step(const vir::ProductStep& node, std::size_t claim) {
        names(node.subject, claim, false);
        steps(node.steps, claim);
    }
    void step(const vir::InductionStep& node, std::size_t claim) {
        steps(node.zero, claim);
        steps(node.successor, claim);
    }
    void step(const vir::LetStep& node, std::size_t claim) {
        names(node.proposition, claim, false);
        for (const vir::Expr& argument : node.arguments) {
            names(argument, claim, false);
        }
        steps(node.body, claim);
    }

    std::size_t add_law(const vir::Law& law) {
        // A trusted law is TRUSTED only where the verdict says so: one that is
        // no explicit assumption is refused (SPEC.md TRUSTED-001).
        const std::optional<obligations::Status> status = verdict([&law](const obligations::Obligation& obligation) {
            return obligation.origin == obligations::Origin::LawProposition && obligation.law == law.id;
        });
        const std::size_t index = claim(obligations::ClaimKind::Law, law.name, law.range.begin,
                                        status.value_or(obligations::Status::Unresolved));
        std::vector<const vir::Expr*> premises;
        if (law.premise.has_value()) {
            premises.push_back(&*law.premise);
        }
        statement(law.parameters, premises, law.proposition, index);
        return index;
    }

    void statement(const std::vector<vir::Parameter>& parameters, const std::vector<const vir::Expr*>& premises,
                   const vir::Expr& conclusion, std::size_t claim) {
        for (const vir::Parameter& parameter : parameters) {
            entries_.add_type(parameter.type);
        }
        for (const vir::Expr* premise : premises) {
            names(*premise, claim, true);
        }
        names(conclusion, claim, true);
        every_value(parameters, premises, conclusion, claim);
    }

    void add_proof(const vir::Proof& proof, const std::map<std::uint32_t, std::size_t>& laws) {
        const auto written = std::ranges::find(program_.proofs, proof.id, &obligations::WrittenProof::id);
        // A proof of a whole law is evidence for the law's claim; its
        // proposition is the law's, already read.
        if (proof.law.has_value() && (written == program_.proofs.end() || written->closes_law)) {
            if (const auto law = laws.find(proof.law->value); law != laws.end()) {
                steps(proof.steps, law->second);
            }
            return;
        }
        std::optional<obligations::Status> status;
        obligations::ClaimKind kind = obligations::ClaimKind::Proof;
        if (proof.law.has_value()) {
            kind = obligations::ClaimKind::LawInstance;
            const bool accepted = std::ranges::any_of(closure_.claims, [&proof](const obligations::ClaimClosure& c) {
                return c.kind == obligations::ClaimKind::LawInstance && c.subject == proof.name &&
                       c.location == proof.range.begin;
            });
            status = accepted ? obligations::Status::Proven : obligations::Status::Unresolved;
        } else {
            status = verdict([&proof](const obligations::Obligation& obligation) {
                return obligation.origin == obligations::Origin::ProofProposition && obligation.proof == proof.id;
            });
        }
        const std::size_t index =
            claim(kind, proof.name, proof.range.begin, status.value_or(obligations::Status::Unresolved));
        statement(proof.parameters, {}, proof.proposition, index);
        steps(proof.steps, index);
    }

    void add_contract(const vir::Function& function, const vir::Contract& contract) {
        const auto verification =
            std::ranges::find(program_.contracts, function.id, &obligations::ContractVerification::function);
        std::optional<obligations::Status> status = obligations::Status::Unresolved;
        if (verification != program_.contracts.end()) {
            if (verification->abstract) {
                status = std::nullopt;
            } else if (std::ranges::any_of(closure_.claims, [&verification](const obligations::ClaimClosure& c) {
                           return c.kind == obligations::ClaimKind::Contract && c.symbol == verification->symbol &&
                                  c.subject == verification->name;
                       })) {
                status = obligations::Status::Proven;
            }
        }
        const std::size_t index =
            claim(obligations::ClaimKind::Contract, function.qualified_name, function.range.begin, status);
        entries_.add_type(function.result);
        std::vector<const vir::Expr*> premises;
        premises.reserve(contract.preconditions.size());
        for (const vir::Expr& precondition : contract.preconditions) {
            premises.push_back(&precondition);
        }
        for (const vir::Expr& measure : contract.measures) {
            names(measure, index, true);
        }
        statement(function.parameters, premises, contract.postcondition, index);
        const std::size_t self = entries_.add_function(function);
        const CoverageUse own{index, CoverageLink::Contract, function.range.begin};
        use(self, &CoverageEntry::referenced, own);
        if (proven(index)) {
            use(self, &CoverageEntry::constrained, own);
        }
        // The body is no statement, but a split on its path exercises states.
        if (function.returned_value.has_value()) {
            walk(*function.returned_value, [&](const vir::Expr& node) {
                if (const auto* split = std::get_if<vir::CaseSplit>(&node.node)) {
                    arms(*split, node, index);
                }
            });
        }
    }

    const obligations::Program& program_;
    const vir::Module& module_;
    const std::vector<obligations::ObligationResult>& results_;
    const obligations::TrustClosure& closure_;
    Entries entries_;
    LawCoverage coverage_;
};

} // namespace

LawCoverage coverage_of(const obligations::Program& program, const vir::Module& module,
                        const std::vector<obligations::ObligationResult>& results,
                        const obligations::TrustClosure& closure) {
    return Builder(program, module, results, closure).build();
}

} // namespace cppl::driver::detail
