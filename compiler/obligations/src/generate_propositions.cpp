// Lowering VIR propositions into core propositions, with the memberships
// their refined quantified variables carry.

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <optional>
#include <ranges>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

using detail::generation::fail;
using detail::generation::TermLowering;

namespace {

using detail::Failure;

using detail::DefinitionMap;

// Lowers a specification expression into a core proposition.
//
// A C++ equality between built-in integer values denotes propositional equality
// of those values. The correspondence holds for this operand type only, and is
// established here rather than assumed anywhere else (SPEC.md 7.3).
// Equivalence duplicates both operands in its derived core representation.
// Bound that expansion before allocating it; source nesting alone is not a
// useful bound for repeated equivalences.
bool fits_proposition(const vir::Expr& expression, std::size_t copies, std::size_t& remaining, unsigned depth = 0) {
    if (depth > 128 || copies > remaining)
        return false;
    remaining -= copies;
    return std::visit(
        [&](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, vir::Connective>) {
                if (node.kind == vir::Connective::Kind::Equivalence) {
                    if (copies > remaining / 2)
                        return false;
                    remaining -= 2 * copies; // And plus two Implies nodes
                    copies *= 2;
                }
            }
            if constexpr (requires { node.operands; }) {
                for (const auto& operand : node.operands)
                    if (!fits_proposition(operand, copies, remaining, depth + 1))
                        return false;
            } else if constexpr (requires { node.arguments; }) {
                for (const auto& argument : node.arguments)
                    if (!fits_proposition(argument, copies, remaining, depth + 1))
                        return false;
            } else if constexpr (std::is_same_v<Node, vir::Universal> || std::is_same_v<Node, vir::Existential>) {
                if (node.binders.size() > remaining / copies)
                    return false;
                remaining -= node.binders.size() * copies;
                for (const auto& body : node.body)
                    if (!fits_proposition(body, copies, remaining, depth + 1))
                        return false;
            }
            return true;
        },
        expression.node);
}

// What a specification's terms may name beyond its binders and the total
// definitions: the binder each characterized application stands for, which a
// contract clause binds (SPEC.md SPECEXPR-006), and the functions whose
// preconditions an application owes where it is evaluated (PURE-008).
struct Reach {
    const detail::CallBindings* calls = nullptr;
    const std::vector<GuardedDefinition>* guarded = nullptr;
};

// Lowers the terms of a specification one at a time, each afresh, so reading a
// subterm again for its definedness conditions draws on no budget the term
// itself already spent. A specification owes the precondition of each guarded
// definition it applies (SPEC.md PURE-008), so it may apply one.
detail::TermLowerer specification_terms(const DefinitionMap& definitions, std::size_t parameter_count,
                                        const Reach& reach) {
    return [&definitions, parameter_count, &reach](const vir::Expr& term) {
        TermLowering lowering(definitions, parameter_count, reach.calls);
        return lowering.specifying(*reach.guarded).lower(term);
    };
}

// Supposes of each binder of a group, outermost first, that it is a value of its
// type (SPEC.md FORALL-001, 8.1). A binder of a refinement type ranges over the
// values of its base type that satisfy the refinement's predicate, so that
// predicate, stated of the binder, is a premise of `body`. Every premise follows
// the whole group, so the group is instantiated exactly as an unrefined one is,
// and what an instantiation then states is the membership its terms owe before
// the body can be used. A binder whose type names no refinement adds nothing,
// so a proposition over such binders is the one stated without this.
// On failure `unstated`, when given, names the binder whose membership could
// not be stated.
std::expected<kernel::Proposition, Failure> suppose_membership(const Program& program,
                                                               const std::vector<vir::Type>& binders,
                                                               kernel::Proposition body,
                                                               const source::SourceLocation& location,
                                                               const vir::Type** unstated = nullptr) {
    for (std::size_t index = binders.size(); index > 0; --index) {
        const vir::Type& binder = binders[index - 1];
        const auto member = detail::refinement_membership(
            program, binder, kernel::Term::variable(kernel::parameter_reference(binders.size(), index - 1)));
        if (!member) {
            if (unstated != nullptr)
                *unstated = &binder;
            return fail("a binder of type '" + vir::describe(binder) +
                            "' has no stated range of values: " + member.error().reason,
                        location);
        }
        if (member->has_value())
            body = kernel::Proposition::implication(**member, std::move(body));
    }
    return body;
}

// States of each binder of an existential group, outermost first, that it is a
// value of its type (SPEC.md EXISTS-001, 9): the witness of a binder of a
// refinement type must satisfy the refinement's predicate, so that predicate,
// stated of the binder, is a conjunct beside `body`. A group of unrefined
// binders states exactly the body.
std::expected<kernel::Proposition, Failure> state_membership(const Program& program,
                                                             const std::vector<vir::Type>& binders,
                                                             kernel::Proposition body,
                                                             const source::SourceLocation& location) {
    for (std::size_t index = binders.size(); index > 0; --index) {
        const vir::Type& binder = binders[index - 1];
        const auto member = detail::refinement_membership(
            program, binder, kernel::Term::variable(kernel::parameter_reference(binders.size(), index - 1)));
        if (!member)
            return fail("a binder of type '" + vir::describe(binder) +
                            "' has no stated range of values: " + member.error().reason,
                        location);
        if (member->has_value())
            body = kernel::Proposition::conjunction(**member, std::move(body));
    }
    return body;
}

// Whether a value of `type` must satisfy a refinement: the type's own, or a
// component's at any depth (SPEC.md 17.6). A type nested past the bound is
// counted as one, so nothing deeper goes unasked.
bool carries_refinement(const vir::Type& type, unsigned depth = 0) {
    if (type.is_refined() || depth > 32)
        return true;
    if (!type.is_value())
        return false;
    return std::ranges::any_of(std::get<vir::ValueType>(type.node).projections, [depth](const vir::Type& component) {
        return carries_refinement(component, depth + 1);
    });
}

} // namespace

namespace detail::generation {

namespace {

using detail::Combination;
using detail::Specification;

// Lowers a proposition with its requirement beside it (`detail::combine`).
std::expected<Specification, Failure> lowered(const vir::Expr& expression, const Program& program,
                                              const DefinitionMap& definitions, std::size_t parameter_count,
                                              const Reach& reach) {
    const source::SourceLocation& location = expression.provenance.range.begin;
    const auto joined = [&](Combination combination, const vir::Expr& left,
                            const vir::Expr& right) -> std::expected<Specification, Failure> {
        auto first = lowered(left, program, definitions, parameter_count, reach);
        if (!first)
            return first;
        auto second = lowered(right, program, definitions, parameter_count, reach);
        if (!second)
            return second;
        return detail::combine(combination, std::move(*first), std::move(*second), location);
    };

    // A quantified proposition states its body of every value, and requires
    // what the body requires of every value.
    if (const auto* quantified = std::get_if<vir::Universal>(&expression.node)) {
        if (!expression.type.is_proposition() || quantified->binders.empty() || quantified->body.size() != 1)
            return fail("malformed universal proposition", location);
        auto body =
            lowered(quantified->body[0], program, definitions, parameter_count + quantified->binders.size(), reach);
        if (!body)
            return body;
        const auto quantify = [&](kernel::Proposition stated) -> std::expected<kernel::Proposition, Failure> {
            auto supposed = suppose_membership(program, quantified->binders, std::move(stated), location);
            if (!supposed)
                return supposed;
            for (const auto& binder : std::views::reverse(quantified->binders)) {
                const auto type = lower_type(binder);
                if (!type)
                    return fail("unsupported quantifier binder type", location);
                *supposed = kernel::Proposition::for_all(*type, std::move(*supposed));
            }
            return supposed;
        };
        auto stated = quantify(std::move(body->stated));
        if (!stated)
            return std::unexpected(stated.error());
        std::optional<kernel::Proposition> required;
        if (body->required.has_value()) {
            auto every = quantify(std::move(*body->required));
            if (!every)
                return std::unexpected(every.error());
            required = std::move(*every);
        }
        // Where the body is defined at every value, it holds at every value
        // exactly where its truth does.
        auto truth = quantify(std::move(body->truth));
        if (!truth)
            return std::unexpected(truth.error());
        return Specification{std::move(*stated), std::move(required), std::move(*truth)};
    }
    // An existential states its body of some value of each binder's type, and
    // nothing about which (SPEC.md 9). Its binders are lowered exactly as a
    // universal's are, outermost first. The body's definedness is part of
    // what it states of the witness, the value at which the body is required
    // (EXISTS-001). It also requires that some value of the binders makes the
    // body defined: otherwise an existential whose body is undefined at every
    // value would state a falsehood, and a premise standing on it would hold
    // vacuously, so that undefined behavior established the implication
    // (SPECEXPR-002).
    if (const auto* existential = std::get_if<vir::Existential>(&expression.node)) {
        if (!expression.type.is_proposition() || existential->binders.empty() || existential->body.size() != 1)
            return fail("malformed existential proposition", location);
        auto body =
            lowered(existential->body[0], program, definitions, parameter_count + existential->binders.size(), reach);
        if (!body)
            return body;
        const auto quantify = [&](kernel::Proposition stated) -> std::expected<kernel::Proposition, Failure> {
            auto witnessed = state_membership(program, existential->binders, std::move(stated), location);
            if (!witnessed)
                return witnessed;
            for (const auto& binder : std::views::reverse(existential->binders)) {
                const auto type = lower_type(binder);
                if (!type)
                    return fail("unsupported quantifier binder type", location);
                *witnessed = kernel::Proposition::exists(*type, std::move(*witnessed));
            }
            return witnessed;
        };
        auto stated = quantify(std::move(body->stated));
        if (!stated)
            return std::unexpected(stated.error());
        std::optional<kernel::Proposition> required;
        if (body->required.has_value()) {
            auto some = quantify(std::move(*body->required));
            if (!some)
                return std::unexpected(some.error());
            required = std::move(*some);
        }
        // Some value making the body defined need not be one making it true,
        // so its truth is what it states, witness and definedness together.
        kernel::Proposition truth = *stated;
        return Specification{std::move(*stated), std::move(required), std::move(truth)};
    }
    // C++ `&&` between Boolean operands states the conjunction of what those
    // operands state (SPEC.md 7.6), and `||` their disjunction (7.8). Each
    // operand is a side-effect-free specification expression, so
    // short-circuiting changes which of them C++ evaluates and never what the
    // statement means. What it changes is where an operand's operations must
    // be defined: the first operand's everywhere, so the other's outcome never
    // hides it (EXPR-016), the second's where the first selects it
    // (BOUNDARYEX-001, ARITH-010).
    if (const auto* binary = std::get_if<vir::Binary>(&expression.node);
        binary != nullptr && (binary->op == vir::BinaryOp::And || binary->op == vir::BinaryOp::Or)) {
        const bool conjunction = binary->op == vir::BinaryOp::And;
        if (!expression.type.is_boolean() || binary->operands.size() != 2 || !binary->operands[0].type.is_boolean() ||
            !binary->operands[1].type.is_boolean())
            return fail(conjunction ? "malformed conjunction" : "malformed disjunction", location);
        return joined(conjunction ? Combination::Conjunction : Combination::Disjunction, binary->operands[0],
                      binary->operands[1]);
    }

    if (const auto* connective = std::get_if<vir::Connective>(&expression.node)) {
        if (!expression.type.is_proposition() || connective->operands.size() != 2)
            return fail("malformed logical connective", location);
        switch (connective->kind) {
            case vir::Connective::Kind::Conjunction:
                return joined(Combination::Conjunction, connective->operands[0], connective->operands[1]);
            case vir::Connective::Kind::Disjunction:
                return joined(Combination::Disjunction, connective->operands[0], connective->operands[1]);
            case vir::Connective::Kind::Equivalence:
                return joined(Combination::Equivalence, connective->operands[0], connective->operands[1]);
        }
        return fail("unknown logical connective", location);
    }

    // A premise's operations must be defined whatever it states, so that an
    // undefined premise never makes the implication hold; the conclusion's
    // where the premise holds (GRAMMAR.md 29, SPECEXPR-002).
    if (const auto* implication = std::get_if<vir::Implication>(&expression.node)) {
        if (!expression.type.is_proposition() || implication->operands.size() != 2)
            return fail("malformed implication proposition", location);
        return joined(Combination::Implication, implication->operands[0], implication->operands[1]);
    }

    if (const auto* equality = std::get_if<vir::FormalEquality>(&expression.node)) {
        const auto type = lower_type(equality->operand_type);
        if (!expression.type.is_proposition() || !type || equality->operands.size() != 2 ||
            !(equality->operands[0].type == equality->operand_type) ||
            !(equality->operands[1].type == equality->operand_type)) {
            return fail("malformed formal equality", location);
        }
        // `Eq<R>(a, b)` equates two values of `R`. Its operands are values of
        // the base type, and nothing here shows them members of `R`, so the
        // equality would hold of values outside the type it names (SPEC.md
        // FORALL-001, REFINE-003). It is refused rather than stated at the base
        // type.
        if (carries_refinement(equality->operand_type)) {
            const vir::Type& named = equality->operand_type;
            return fail("formal equality at '" +
                            (named.is_refined() ? named.refinements.front().name : vir::spelled(named)) +
                            "' equates values of a refinement type, and its operands are not shown to be values of "
                            "it; state the equality at its base type",
                        location);
        }
        TermLowering lowering(definitions, parameter_count, reach.calls);
        lowering.specifying(*reach.guarded);
        auto lhs = lowering.lower(equality->operands[0]);
        if (!lhs)
            return std::unexpected(lhs.error());
        auto rhs = lowering.lower(equality->operands[1]);
        if (!rhs)
            return std::unexpected(rhs.error());
        auto required =
            detail::definedness_of(expression, specification_terms(definitions, parameter_count, reach), reach.guarded);
        if (!required)
            return std::unexpected(required.error());
        kernel::Proposition truth = kernel::Proposition::equality(*type, std::move(*lhs), std::move(*rhs));
        return Specification{detail::requiring(*required, truth), std::move(*required), std::move(truth)};
    }

    // A C++ condition states that it evaluates to true, and that every
    // operation it would evaluate on the way is defined: undefined behavior
    // never gives a specification its meaning (SPEC.md ARITH-010,
    // ADMISSIBLE-005). A condition with no such operation states its truth
    // alone, exactly as before.
    if (!expression.type.is_boolean())
        return fail("it does not state a comparison", location);
    return detail::specification(expression, specification_terms(definitions, parameter_count, reach), reach.guarded);
}

} // namespace

std::expected<kernel::Proposition, Failure> lower_proposition(const vir::Expr& expression, const Program& program,
                                                              const DefinitionMap& definitions,
                                                              std::size_t parameter_count) {
    std::size_t expansion_budget = 16384;
    if (!fits_proposition(expression, 1, expansion_budget))
        return fail("logical proposition expansion exceeds the supported limit", expression.provenance.range.begin);
    const Reach reach{nullptr, &program.guarded};
    auto proposition = lowered(expression, program, definitions, parameter_count, reach);
    if (!proposition)
        return std::unexpected(proposition.error());
    return std::move(proposition->stated);
}

std::expected<kernel::Proposition, Failure> lower_applying(const vir::Expr& expression, const Program& program,
                                                           const DefinitionMap& definitions,
                                                           std::size_t parameter_count, const CallBindings& calls,
                                                           const std::vector<GuardedDefinition>& guarded) {
    std::size_t expansion_budget = 16384;
    if (!fits_proposition(expression, 1, expansion_budget))
        return fail("logical proposition expansion exceeds the supported limit", expression.provenance.range.begin);
    const Reach reach{&calls, &guarded};
    auto proposition = lowered(expression, program, definitions, parameter_count, reach);
    if (!proposition)
        return std::unexpected(proposition.error());
    return std::move(proposition->stated);
}
// Closes a proposition over a declaration's parameters, outermost first. A
// parameter is quantified as a binder is (SPEC.md 8), so a refined parameter
// ranges over the values of its type and its membership is supposed of it
// before the declaration's own premise.
std::optional<kernel::Proposition> quantify_over(const Program& program, const std::vector<vir::Parameter>& parameters,
                                                 kernel::Proposition body, std::string& unrepresented) {
    std::vector<vir::Type> types;
    types.reserve(parameters.size());
    for (const auto& parameter : parameters)
        types.push_back(parameter.type);
    const vir::Type* unstated = nullptr;
    auto ranged = suppose_membership(program, types, std::move(body), {}, &unstated);
    if (!ranged) {
        unrepresented = unstated != nullptr ? vir::describe(*unstated) : ranged.error().reason;
        return std::nullopt;
    }
    body = std::move(*ranged);
    for (const auto& parameter : std::views::reverse(parameters)) {
        const std::optional<kernel::Type> binder = lower_type(parameter.type);
        if (!binder.has_value()) {
            unrepresented = vir::describe(parameter.type);
            return std::nullopt;
        }
        body = kernel::Proposition::for_all(*binder, std::move(body));
    }
    return body;
}

} // namespace detail::generation

} // namespace cppl::obligations
