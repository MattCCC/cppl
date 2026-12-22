// Lowering VIR propositions into core propositions, with the memberships
// their refined quantified variables carry.

#include "bits.hpp"
#include "contracts_conditions.hpp"
#include "cppl/elaboration/index_references.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"
#include "math_collections.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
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
    const detail::VersionBindings* versions = nullptr;
    const detail::OpaqueBindings* opaque = nullptr;
    const detail::IndexApplications* indices = nullptr;
};

// Move only references to source quantifier binders past additional logical
// path binders. Never shift function parameter positions, opaque loop-head
// versions, call bindings or replayed values. The latter already have absolute
// logical positions and are interpreted at the extended depth by TermLowering.
// Check the source scope before shifting: malformed VIR may not turn a free
// reference into one of the path's extra binders.
bool relocate_quantifiers(vir::Expr& expression, std::size_t parameters, std::size_t extra, std::size_t quantified = 0,
                          unsigned depth = 0) {
    if (depth > 128 || parameters > 65536 || quantified > 65536 || extra > 65536 ||
        parameters + quantified + extra > 65536)
        return false;
    const auto relocate = [&](std::uint32_t& position, std::size_t preceding) {
        if (preceding > 65536 - quantified || position >= parameters + quantified + preceding)
            return false;
        if (position >= parameters)
            position += static_cast<std::uint32_t>(extra);
        return true;
    };
    if (!elaboration::visit_index_references(expression, relocate))
        return false;
    if (auto* ref = std::get_if<vir::ParameterRef>(&expression.node))
        return relocate(ref->parameter, 0);
    return std::visit(
        [&](auto& node) {
            using Node = std::decay_t<decltype(node)>;
            const auto all = [&](auto& children, std::size_t nested) {
                for (auto& child : children)
                    if (!relocate_quantifiers(child, parameters, extra, nested, depth + 1))
                        return false;
                return true;
            };
            if constexpr (std::is_same_v<Node, vir::Universal> || std::is_same_v<Node, vir::Existential>) {
                if (node.body.size() != 1 || node.binders.empty() || node.binders.size() > 65536 - quantified)
                    return false;
                return all(node.body, quantified + node.binders.size());
            } else if constexpr (requires { node.operands; }) {
                return all(node.operands, quantified);
            } else if constexpr (requires { node.arguments; }) {
                return all(node.arguments, quantified);
            } else {
                return true;
            }
        },
        expression.node);
}

// Lowers the terms of a specification one at a time, each afresh, so reading a
// subterm again for its definedness conditions draws on no budget the term
// itself already spent. A specification owes the precondition of each guarded
// definition it applies (SPEC.md PURE-008), so it may apply one.
detail::TermLowerer specification_terms(const DefinitionMap& definitions, std::size_t parameter_count,
                                        const Reach& reach) {
    return [&definitions, parameter_count, &reach](const vir::Expr& term) {
        TermLowering lowering(definitions, parameter_count, reach.calls, reach.versions, reach.opaque);
        return lowering.specifying(*reach.guarded).lower(term);
    };
}

std::expected<std::optional<kernel::Proposition>, Failure> binder_membership(
    const Program& program, const vir::Type& binder, std::size_t count, std::size_t position,
    std::optional<kernel::Proposition>& domains, const detail::IndexApplications* indices) {
    const detail::contracts::IndexLowerer lower = [=](const vir::Expr& term) -> std::expected<kernel::Term, Failure> {
        const auto* ref = std::get_if<vir::ParameterRef>(&term.node);
        if (!ref || ref->parameter >= position)
            return fail("a collection index must precede its binder (SPEC.md DEP-006)", {});
        return kernel::Term::variable(kernel::parameter_reference(count, ref->parameter));
    };
    return detail::contracts::membership(program, binder,
                                         kernel::Term::variable(kernel::parameter_reference(count, position)), &lower,
                                         &domains, indices, count);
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
std::expected<kernel::Proposition, Failure> suppose_membership(
    const Program& program, const std::vector<vir::Type>& binders, kernel::Proposition body,
    const source::SourceLocation& location, std::size_t outer, const vir::Type** unstated = nullptr,
    bool* needs_domain = nullptr, const detail::IndexApplications* indices = nullptr) {
    for (std::size_t index = binders.size(); index > 0; --index) {
        const vir::Type& binder = binders[index - 1];
        std::optional<kernel::Proposition> domains;
        const auto member =
            binder_membership(program, binder, outer + binders.size(), outer + index - 1, domains, indices);
        if (!member) {
            if (unstated != nullptr)
                *unstated = &binder;
            return fail("a binder of type '" + vir::describe(binder) +
                            "' has no stated range of values: " + member.error().reason,
                        location);
        }
        if (member->has_value())
            body = kernel::Proposition::implication(**member, std::move(body));
        if (domains) {
            if (needs_domain)
                *needs_domain = true;
            body = kernel::Proposition::conjunction(std::move(*domains), std::move(body));
        }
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
                                                             const source::SourceLocation& location, std::size_t outer,
                                                             bool& needs_domain,
                                                             const detail::IndexApplications* indices) {
    for (std::size_t index = binders.size(); index > 0; --index) {
        const vir::Type& binder = binders[index - 1];
        std::optional<kernel::Proposition> domains;
        const auto member =
            binder_membership(program, binder, outer + binders.size(), outer + index - 1, domains, indices);
        if (!member)
            return fail("a binder of type '" + vir::describe(binder) +
                            "' has no stated range of values: " + member.error().reason,
                        location);
        if (member->has_value())
            body = kernel::Proposition::conjunction(**member, std::move(body));
        if (domains) {
            needs_domain = true;
            body = kernel::Proposition::conjunction(std::move(*domains), std::move(body));
        }
    }
    return body;
}

} // namespace

namespace detail::generation {

static bool uses_guarded_call(const source::BoundIndex& binding) {
    return binding.operation == source::IndexOperation::GuardedCall ||
           std::ranges::any_of(binding.operands, uses_guarded_call);
}

// A domain condition belongs to formation of the binder. In particular
// a later premise of the law cannot justify forming its earlier types.
static bool uses_guarded_index(const vir::Type& type) {
    for (const auto& refinement : type.refinements)
        if (std::ranges::any_of(refinement.bindings, uses_guarded_call))
            return true;
    const auto* value = std::get_if<vir::ValueType>(&type.node);
    return value && std::ranges::any_of(value->projections, uses_guarded_index);
}

void explain_binders(const vir::Law& law, Obligation& obligation) {
    const auto explain_domain = [&](const auto& quantifier) {
        for (const auto& binder : quantifier.binders) {
            if (!uses_guarded_index(binder))
                continue;
            const auto domain = source::math_domain(binder.representation.identity);
            const std::string name = domain == source::MathDomain::Map        ? "@Map<...>"
                                     : domain == source::MathDomain::Set      ? "@Set<...>"
                                     : domain == source::MathDomain::Sequence ? "@Seq<...>"
                                                                              : vir::describe(binder);
            obligation.explanation.push_back(
                "quantifier binder type '" + name +
                "' requires a defined index before testing membership (SPEC.md FORALL-001, EXISTS-001). "
                "Prove the call preconditions using earlier binders (SPEC.md DEP-009, PURE-008)");
        }
    };
    if (const auto* all = std::get_if<vir::Universal>(&law.proposition.node))
        explain_domain(*all);
    if (const auto* exists = std::get_if<vir::Existential>(&law.proposition.node))
        explain_domain(*exists);
    // EXISTS-003. The domain can be represented even where there is
    // no introduction from its individual fields. Explain that limit
    // only if evidence for the existential cannot be constructed.
    if (const auto* some = std::get_if<vir::Existential>(&law.proposition.node)) {
        for (const auto& binder : some->binders) {
            if (binder.representation.kind == source::RepresentationKind::Record)
                obligation.explanation.push_back(
                    "quantifier binder type '" + binder.representation.name +
                    "' is not modeled by a record constructor in the formal core. Supply a whole value, "
                    "a projection or evidence for the existential (SPEC.md EXISTS-003)");
        }
    }
    for (const vir::Parameter& parameter : law.parameters) {
        obligation.binder_names.push_back(parameter.name);
        if (uses_guarded_index(parameter.type))
            obligation.explanation.push_back(
                "in the type of '" + parameter.name +
                "', a collection index must resolve to a representable constant or a defined expression. "
                "A call must owe no precondition left unproved by the earlier binders (SPEC.md DEP-009, PURE-008)");
    }
}

namespace {

using detail::Combination;
using detail::Specification;

// The first application of a Law anywhere in `expression`, or null.
const vir::Expr* law_application(const vir::Expr& expression, const Program& program) {
    if (program.law_statements.empty())
        return nullptr;
    if (const auto* applied = std::get_if<vir::Call>(&expression.node);
        applied && !applied->formal_membership && program.law_statement(applied->callee.usr))
        return &expression;
    return std::visit(
        [&](const auto& node) -> const vir::Expr* {
            using Node = std::decay_t<decltype(node)>;
            const vir::Expr* found = nullptr;
            [[maybe_unused]] const auto search = [&](const auto& children) {
                for (const auto& child : children)
                    if (found == nullptr)
                        found = law_application(child, program);
            };
            if constexpr (requires { node.operands; })
                search(node.operands);
            if constexpr (requires { node.arguments; })
                search(node.arguments);
            if constexpr (std::is_same_v<Node, vir::Universal> || std::is_same_v<Node, vir::Existential>)
                search(node.body);
            return found;
        },
        expression.node);
}

// A Law application states a proposition and has no value (SPEC.md 10.4), so
// none may stand where a C++ expression is evaluated.
std::unexpected<Failure> applied_as_value(const vir::Expr& application, const Program& program) {
    const auto* law = program.law_statement(std::get<vir::Call>(application.node).callee.usr);
    return fail("law '" + law->name +
                    "' is applied inside a C++ expression, and a Law application states a proposition and has no "
                    "value: it stands whole, or under '!', '&&', '||', '==>', '<==>' and quantifiers (SPEC.md LAW-003)",
                application.provenance.range.begin);
}

// What an application of a Law denotes: the Law's own proposition at the
// arguments (SPEC.md LAW-003, PROOF-009), each owing what defines its value.
// Nothing here supposes the Law: applying one states what it claims, proven,
// unproven or trusted.
std::expected<Specification, Failure> applied_law(const vir::Expr& expression, const vir::Call& applied,
                                                  const LawStatement& law, const Program& program,
                                                  const DefinitionMap& definitions, std::size_t parameter_count,
                                                  const Reach& reach) {
    const source::SourceLocation& location = expression.provenance.range.begin;
    if (!law.statement)
        return fail("it applies law '" + law.name +
                        "', which is not stated to the formal core before it, and a proposition applies only laws "
                        "stated before it (SPEC.md LAW-008)",
                    location);
    if (!expression.type.is_boolean() || applied.library || applied.validation || !applied.effects.empty() ||
        !applied.dispatch.empty() || applied.arguments.size() != law.parameters)
        return fail("malformed application of law '" + law.name + "'", location);

    auto lower = specification_terms(definitions, parameter_count, reach);
    std::vector<kernel::Term> arguments;
    std::optional<kernel::Proposition> required;
    std::uint64_t written = 1;
    for (const vir::Expr& argument : applied.arguments) {
        if (const auto* nested = law_application(argument, program))
            return applied_as_value(*nested, program);
        auto term = lower(argument);
        if (!term)
            return std::unexpected(term.error());
        auto defined =
            detail::definedness_of(argument, lower, reach.guarded, &program, {reach.indices, parameter_count});
        if (!defined)
            return std::unexpected(defined.error());
        required = detail::conjoined(std::move(required), std::move(*defined));
        written += detail::term_nodes(*term, detail::kMaxSpecificationNodes);
        arguments.push_back(std::move(*term));
    }

    // A law applying laws restates each of them, so a chain of laws grows with
    // every link. Measured before the arguments are copied into it.
    const std::uint64_t stated =
        detail::proposition_nodes(*law.statement, detail::kMaxSpecificationNodes) +
        (law.required ? detail::proposition_nodes(*law.required, detail::kMaxSpecificationNodes) : std::uint64_t{0});
    if (stated * written > detail::kMaxSpecificationNodes)
        return fail("applying law '" + law.name + "' here would state more than " +
                        std::to_string(detail::kMaxSpecificationNodes) +
                        " nodes, and it is refused rather than built; apply it in several smaller propositions",
                    location);

    const auto instance = [&](kernel::Proposition closed) -> std::optional<kernel::Proposition> {
        for (std::size_t index = 0; index < arguments.size(); ++index) {
            const auto* quantified = std::get_if<kernel::Forall>(&closed.node);
            const auto type = lower_type(applied.arguments[index].type);
            if (quantified == nullptr || !type || *type != quantified->binder)
                return std::nullopt;
            closed = kernel::instantiate(*quantified->body, arguments[index]);
        }
        return closed;
    };
    auto truth = instance(*law.statement);
    if (!truth)
        return fail("an argument of law '" + law.name + "' is not a value of the type the law quantifies over",
                    location);
    if (law.required) {
        auto owed = instance(*law.required);
        if (!owed)
            return fail("malformed application of law '" + law.name + "'", location);
        required = detail::conjoined(std::move(required), std::move(owed));
    }
    return Specification{detail::requiring(required, *truth), std::move(required), std::move(*truth)};
}

// Lowers a proposition with its requirement beside it (`detail::combine`).
std::expected<Specification, Failure> lowered(const vir::Expr& expression, const Program& program,
                                              const DefinitionMap& definitions, std::size_t parameter_count,
                                              const Reach& reach) {
    const source::SourceLocation& location = expression.provenance.range.begin;
    if (const auto* applied = std::get_if<vir::Call>(&expression.node); applied && applied->formal_membership) {
        if (!expression.type.is_proposition() || applied->library || applied->validation || !applied->effects.empty() ||
            !applied->dispatch.empty())
            return fail("malformed proof-only indexed refinement application", location);
        const auto* predicate = program.refinement(*applied->formal_membership);
        if (!predicate || predicate->identity != *applied->formal_membership || predicate->parameters.size() < 2 ||
            predicate->parameters.size() > 33 ||
            predicate->parameters.size() + (applied->dependent_equality ? 1u : 0u) != applied->arguments.size())
            return fail("dependent refinement has no exact resolved predicate telescope", location);
        auto lower = specification_terms(definitions, parameter_count, reach);
        std::vector<kernel::Term> arguments;
        std::optional<kernel::Proposition> required;
        for (std::size_t i = 0; i < applied->arguments.size(); ++i) {
            const auto& argument = applied->arguments[i];
            const auto type = lower_type(argument.type);
            if (!type || *type != predicate->parameters[std::min(i, predicate->parameters.size() - 1)])
                return fail("dependent refinement argument does not match its declared core type", location);
            auto term = lower(argument);
            if (!term)
                return std::unexpected(term.error());
            auto defined =
                detail::definedness_of(argument, lower, reach.guarded, &program, {reach.indices, parameter_count});
            if (!defined)
                return std::unexpected(defined.error());
            if (*defined)
                required = required ? kernel::Proposition::conjunction(std::move(*required), std::move(**defined))
                                    : std::move(**defined);
            arguments.push_back(std::move(*term));
        }
        // The index tuple is shared by both equality operands. Remove the
        // second operand before specializing, then replace only the value
        // slot for the second membership. Substitution remains capture-safe.
        std::optional<kernel::Term> right;
        if (applied->dependent_equality) {
            right = std::move(arguments.back());
            arguments.pop_back();
        }
        auto member = kernel::lowering::open_membership(program.context, predicate->parameters, predicate->predicate,
                                                        arguments, predicate->index_requirements);
        if (!member)
            return fail(member.error().detail, location);
        required = detail::conjoined(std::move(required), std::move(member->domain));
        auto truth = std::move(member->member);
        if (right) {
            const auto left = arguments.back();
            required = detail::conjoined(std::move(required), std::move(truth));
            arguments.back() = *right;
            auto other = kernel::lowering::open_membership(program.context, predicate->parameters, predicate->predicate,
                                                           arguments);
            if (!other)
                return fail(other.error().detail, location);
            required = detail::conjoined(std::move(required), std::move(other->member));
            if (!predicate->verification_carrier)
                return fail("dependent equality has no verification carrier metadata", location);
            const auto carrier = lower_type(*predicate->verification_carrier);
            if (!carrier || *carrier != predicate->parameters.back())
                return fail("dependent equality has an inconsistent verification carrier", location);
            auto equality = math_collections::equivalent(*predicate->verification_carrier, left, *right);
            if (!equality)
                return std::unexpected(equality.error());
            truth = std::move(*equality);
        }
        return Specification{detail::requiring(required, truth), std::move(required), std::move(truth)};
    }
    if (const auto* applied = std::get_if<vir::Call>(&expression.node)) {
        if (const auto* law = program.law_statement(applied->callee.usr))
            return applied_law(expression, *applied, *law, program, definitions, parameter_count, reach);
    }
    // `!` of what a Law states is its negation: no C++ value is there to
    // invert, so the operand's proposition is refuted, and what it requires is
    // still owed (SPEC.md SPECEXPR-002).
    if (const auto* negation = std::get_if<vir::Negation>(&expression.node);
        negation && negation->operands.size() == 1 && law_application(expression, program)) {
        if (!expression.type.is_boolean() || !negation->operands[0].type.is_boolean())
            return fail("malformed negation", location);
        auto operand = lowered(negation->operands[0], program, definitions, parameter_count, reach);
        if (!operand)
            return operand;
        auto truth = kernel::Proposition::implication(std::move(operand->truth), kernel::Proposition::falsity());
        return Specification{detail::requiring(operand->required, truth), std::move(operand->required),
                             std::move(truth)};
    }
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
        bool needs_domain = false;
        const auto quantify = [&](kernel::Proposition stated) -> std::expected<kernel::Proposition, Failure> {
            auto supposed = suppose_membership(program, quantified->binders, std::move(stated), location,
                                               parameter_count, nullptr, &needs_domain, reach.indices);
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
        // A type argument can require a proof even when the body is total.
        // Quantify that requirement before any use as a premise.
        if (needs_domain && !body->required)
            body->required = kernel::predicate(kernel::Term::literal(kernel::kBoolean, 1), true);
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
    // (SPECEXPR-002, SPECEXPR-008). No term names a value of a binder that is
    // no integer, so there it is every value or some value: the same wherever
    // the binders range over a value, and over none nothing is evaluated.
    if (const auto* existential = std::get_if<vir::Existential>(&expression.node)) {
        if (!expression.type.is_proposition() || existential->binders.empty() || existential->body.size() != 1)
            return fail("malformed existential proposition", location);
        auto body =
            lowered(existential->body[0], program, definitions, parameter_count + existential->binders.size(), reach);
        if (!body)
            return body;
        bool needs_domain = false;
        const auto quantify = [&](kernel::Proposition stated) -> std::expected<kernel::Proposition, Failure> {
            auto witnessed = state_membership(program, existential->binders, std::move(stated), location,
                                              parameter_count, needs_domain, reach.indices);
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
        if (needs_domain && !body->required)
            body->required = kernel::predicate(kernel::Term::literal(kernel::kBoolean, 1), true);
        if (body->required.has_value()) {
            auto some = quantify(*body->required);
            auto every = suppose_membership(program, existential->binders, std::move(*body->required), location,
                                            parameter_count, nullptr, &needs_domain, reach.indices);
            if (!some || !every)
                return std::unexpected(!some ? some.error() : every.error());
            bool named = true;
            for (const auto& binder : std::views::reverse(existential->binders)) {
                const auto type = lower_type(binder);
                if (!type)
                    return fail("unsupported quantifier binder type", location);
                named = named && type->is_integer();
                *every = kernel::Proposition::for_all(*type, std::move(*every));
            }
            required = named ? std::move(*some) : kernel::Proposition::disjunction(std::move(*every), std::move(*some));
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

    if (const auto* application = law_application(expression, program))
        return applied_as_value(*application, program);
    if (const auto* equality = std::get_if<vir::FormalEquality>(&expression.node)) {
        const auto type = lower_type(equality->operand_type);
        if (!expression.type.is_proposition() || !type || equality->operands.size() != 2 ||
            !(equality->operands[0].type == equality->operand_type) ||
            !(equality->operands[1].type == equality->operand_type)) {
            return fail("malformed formal equality", location);
        }
        // The core equality is at the erased base type. The definedness walk
        // separately owes both memberships at the exact verification type
        // written in Eq<R>; neither the premise nor an enclosing connective
        // may use the equality without those requirements.
        TermLowering lowering(definitions, parameter_count, reach.calls, reach.versions, reach.opaque);
        lowering.specifying(*reach.guarded);
        auto lhs = lowering.lower(equality->operands[0]);
        if (!lhs)
            return std::unexpected(lhs.error());
        auto rhs = lowering.lower(equality->operands[1]);
        if (!rhs)
            return std::unexpected(rhs.error());
        auto required = detail::definedness_of(expression, specification_terms(definitions, parameter_count, reach),
                                               reach.guarded, &program, {reach.indices, parameter_count});
        if (!required)
            return std::unexpected(required.error());
        auto truth = math_collections::equivalent(equality->operand_type, *lhs, *rhs);
        if (!truth)
            return std::unexpected(truth.error());
        return Specification{detail::requiring(*required, *truth), std::move(*required), std::move(*truth)};
    }

    // A C++ condition states that it evaluates to true, and that every
    // operation it would evaluate on the way is defined: undefined behavior
    // never gives a specification its meaning (SPEC.md ARITH-010,
    // ADMISSIBLE-005). A condition with no such operation states its truth
    // alone, exactly as before.
    if (!expression.type.is_boolean())
        return fail("it does not state a comparison", location);
    return detail::specification(expression, specification_terms(definitions, parameter_count, reach), reach.guarded,
                                 &program, {reach.indices, parameter_count});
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

std::expected<kernel::Proposition, Failure> lower_truth(const vir::Expr& expression, const Program& program,
                                                        const DefinitionMap& definitions, std::size_t parameter_count) {
    std::size_t expansion_budget = 16384;
    if (!fits_proposition(expression, 1, expansion_budget))
        return fail("logical proposition expansion exceeds the supported limit", expression.provenance.range.begin);
    const Reach reach{nullptr, &program.guarded};
    auto proposition = lowered(expression, program, definitions, parameter_count, reach);
    if (!proposition)
        return std::unexpected(proposition.error());
    return std::move(proposition->truth);
}

std::expected<std::optional<kernel::Proposition>, Failure> lower_proposition_requirements(
    const vir::Expr& expression, const Program& program, const DefinitionMap& definitions,
    std::size_t parameter_count) {
    std::size_t expansion_budget = 16384;
    if (!fits_proposition(expression, 1, expansion_budget))
        return fail("logical proposition expansion exceeds the supported limit", expression.provenance.range.begin);
    const Reach reach{nullptr, &program.guarded};
    auto proposition = lowered(expression, program, definitions, parameter_count, reach);
    if (!proposition)
        return std::unexpected(proposition.error());
    return std::move(proposition->required);
}

bool owes_definedness(const Program& program, const DefinitionMap& definitions, const vir::Expr& expression,
                      std::size_t parameter_count) {
    const auto required = lower_proposition_requirements(expression, program, definitions, parameter_count);
    return required.has_value() && required->has_value();
}

std::expected<kernel::Proposition, Failure> range_dependent_parameters(const Program& program,
                                                                       const DefinitionMap& definitions,
                                                                       const std::vector<vir::Parameter>& parameters,
                                                                       const std::vector<vir::Expr>& memberships,
                                                                       kernel::Proposition body, bool reuse_existing) {
    if (memberships.empty())
        return body;
    if (memberships.size() > parameters.size() || parameters.size() > 4096)
        return fail("dependent signature exceeds its binder limit", {});
    std::vector<Specification> guards;
    std::optional<std::uint32_t> previous;
    const Reach reach{nullptr, &program.guarded};
    for (const auto& membership : memberships) {
        const auto* call = std::get_if<vir::Call>(&membership.node);
        const auto* self =
            call && !call->arguments.empty() ? std::get_if<vir::ParameterRef>(&call->arguments.back().node) : nullptr;
        if (!call || !call->formal_membership || call->dependent_equality || !self ||
            self->parameter >= parameters.size() || (previous && self->parameter <= *previous))
            return fail("dependent signature has an invalid membership telescope", membership.provenance.range.begin);
        previous = self->parameter;
        std::size_t scope_budget = 16384;
        const auto scoped = [&](const auto& recurse, const vir::Expr& term, unsigned depth) -> bool {
            if (depth > 128 || scope_budget == 0)
                return false;
            --scope_budget;
            if (const auto* parameter = std::get_if<vir::ParameterRef>(&term.node))
                return parameter->parameter < self->parameter && parameter->parameter < parameters.size() &&
                       term.type.erased() == parameters[parameter->parameter].type.erased();
            // No executable storage, runtime calls with effects, or new
            // logical binders may enter a type index via malformed VIR.
            if (std::holds_alternative<vir::PlaceRef>(term.node) ||
                std::holds_alternative<vir::PlaceVersion>(term.node) ||
                std::holds_alternative<vir::EntryValue>(term.node) ||
                std::holds_alternative<vir::Universal>(term.node) ||
                std::holds_alternative<vir::Existential>(term.node))
                return false;
            if (const auto* applied = std::get_if<vir::Call>(&term.node);
                applied && (applied->formal_membership || !applied->effects.empty() || !applied->dispatch.empty()))
                return false;
            return std::visit(
                [&](const auto& node) {
                    if constexpr (requires { node.arguments; }) {
                        for (const auto& argument : node.arguments)
                            if (!recurse(recurse, argument, depth + 1))
                                return false;
                    }
                    if constexpr (requires { node.operands; }) {
                        for (const auto& operand : node.operands)
                            if (!recurse(recurse, operand, depth + 1))
                                return false;
                    }
                    return true;
                },
                term.node);
        };
        if (!(call->arguments.back().type.erased() == parameters[self->parameter].type.erased()))
            return fail("dependent signature has an inconsistent self type", membership.provenance.range.begin);
        for (std::size_t i = 0; i + 1 < call->arguments.size(); ++i)
            if (!scoped(scoped, call->arguments[i], 0))
                return fail("dependent signature index reads outside its preceding value parameters",
                            membership.provenance.range.begin);
        std::size_t budget = 16384;
        if (!fits_proposition(membership, 1, budget))
            return fail("dependent signature membership exceeds its expansion limit",
                        membership.provenance.range.begin);
        auto guard = lowered(membership, program, definitions, parameters.size(), reach);
        if (!guard)
            return std::unexpected(guard.error());
        guards.push_back(std::move(*guard));
    }
    // A proof of its own law already receives precisely this telescope
    // through instantiation. Reuse it only when every required conjunct and
    // implication antecedent is structurally identical, in source order.
    if (reuse_existing) {
        const kernel::Proposition* inner = &body;
        bool identical = true;
        for (const auto& guard : guards) {
            if (guard.required) {
                const auto* and_ = std::get_if<kernel::And>(&inner->node);
                if (!and_ || *and_->left != *guard.required) {
                    identical = false;
                    break;
                }
                inner = &*and_->right;
            }
            const auto* implies = std::get_if<kernel::Implies>(&inner->node);
            if (!implies || *implies->premise != guard.truth) {
                identical = false;
                break;
            }
            inner = &*implies->conclusion;
        }
        if (identical)
            return body;
    }
    for (auto& guard : std::views::reverse(guards)) {
        body = kernel::Proposition::implication(std::move(guard.truth), std::move(body));
        // Invalid indices are not an empty family that proves everything.
        // Their requirements are owed before the membership is supposed.
        if (guard.required)
            body = kernel::Proposition::conjunction(std::move(*guard.required), std::move(body));
    }
    return body;
}

std::expected<kernel::Proposition, Failure> lower_applying(const vir::Expr& expression, const Program& program,
                                                           const DefinitionMap& definitions,
                                                           std::size_t parameter_count, const CallBindings& calls,
                                                           const std::vector<GuardedDefinition>& guarded,
                                                           const IndexApplications& indices) {
    std::size_t expansion_budget = 16384;
    if (!fits_proposition(expression, 1, expansion_budget))
        return fail("logical proposition expansion exceeds the supported limit", expression.provenance.range.begin);
    // SPECEXPR-006. Each characterized value binds between the original
    // parameters and any quantifiers in this clause. Move their bound
    // occurrences, including dependent indices, past the whole group.
    // Calls have distinct IDs and already carry their logical positions.
    vir::Expr relocated = expression;
    const auto extra = calls.size() + indices.terms.size();
    if (extra > parameter_count || !relocate_quantifiers(relocated, parameter_count - extra, extra))
        return fail("a contract clause reads outside its source binder scope (SPEC.md SPECEXPR-006)",
                    expression.provenance.range.begin);
    const Reach reach{&calls, &guarded, nullptr, nullptr, indices.terms.empty() ? nullptr : &indices};
    auto proposition = lowered(relocated, program, definitions, parameter_count, reach);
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
    auto ranged = suppose_membership(program, types, std::move(body), {}, 0, &unstated);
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

std::expected<std::optional<kernel::Proposition>, Failure> law_requirements(const vir::Law& law, const Program& program,
                                                                            const DefinitionMap& definitions) {
    const Reach reach{nullptr, &program.guarded};
    const std::size_t parameters = law.parameters.size();
    auto stated = lowered(law.proposition, program, definitions, parameters, reach);
    if (!stated)
        return std::unexpected(stated.error());
    if (law.premise) {
        auto premise = lowered(*law.premise, program, definitions, parameters, reach);
        if (!premise)
            return std::unexpected(premise.error());
        stated = detail::combine(detail::Combination::Implication, std::move(*premise), std::move(*stated),
                                 law.proposition.provenance.range.begin);
        if (!stated)
            return std::unexpected(stated.error());
    }
    auto required = std::move(stated->required);
    for (const auto& membership : law.dependent_parameters) {
        if (required)
            break;
        auto indexed = lowered(membership, program, definitions, parameters, reach);
        if (!indexed)
            return std::unexpected(indexed.error());
        // What an index owes is owed in front of its membership, whatever
        // stands behind it.
        if (indexed->required)
            required = kernel::predicate(kernel::Term::literal(kernel::kBoolean, 1), true);
    }
    if (!required)
        return std::nullopt;
    auto ranged = range_dependent_parameters(program, definitions, law.parameters, law.dependent_parameters,
                                             std::move(*required));
    if (!ranged)
        return std::unexpected(ranged.error());
    std::string unrepresented;
    auto closed = quantify_over(program, law.parameters, std::move(*ranged), unrepresented);
    if (!closed)
        return fail("it quantifies over '" + unrepresented + "'", law.range.begin);
    return closed;
}

std::expected<std::optional<kernel::Proposition>, Failure> premise_requirements(const vir::Law& law,
                                                                                const Program& program,
                                                                                const DefinitionMap& definitions) {
    if (!law.premise)
        return std::nullopt;
    const Reach reach{nullptr, &program.guarded};
    auto premise = lowered(*law.premise, program, definitions, law.parameters.size(), reach);
    if (!premise)
        return std::unexpected(premise.error());
    if (!premise->required)
        return std::nullopt;
    auto ranged = range_dependent_parameters(program, definitions, law.parameters, law.dependent_parameters,
                                             std::move(*premise->required));
    if (!ranged)
        return std::unexpected(ranged.error());
    std::string unrepresented;
    auto closed = quantify_over(program, law.parameters, std::move(*ranged), unrepresented);
    if (!closed)
        return fail("it quantifies over '" + unrepresented + "'", law.premise_range.begin);
    return closed;
}

std::expected<kernel::Proposition, Failure> lower_in_scope(const vir::Expr& expression, const Program& program,
                                                           const DefinitionMap& definitions,
                                                           std::size_t source_parameters, std::size_t logical_binders,
                                                           const CallBindings& calls, const VersionBindings& versions,
                                                           const OpaqueBindings& opaque) {
    std::size_t expansion_budget = 16384;
    if (logical_binders < source_parameters)
        return fail("a path specification has too few binders", expression.provenance.range.begin);
    if (!fits_proposition(expression, 1, expansion_budget))
        return fail("path specification exceeds the expansion budget (16384 nodes, depth 128). "
                    "Split nested connectives into smaller clauses",
                    expression.provenance.range.begin);
    vir::Expr relocated = expression;
    if (!relocate_quantifiers(relocated, source_parameters, logical_binders - source_parameters))
        return fail("a path specification reads outside its source binder scope", expression.provenance.range.begin);
    const Reach reach{&calls, &program.guarded, &versions, &opaque};
    auto proposition = lowered(relocated, program, definitions, logical_binders, reach);
    if (!proposition)
        return std::unexpected(proposition.error());
    return std::move(proposition->stated);
}

} // namespace detail::generation

std::expected<kernel::Proposition, detail::Failure> detail::lower_scoped_predicate(
    const vir::Expr& expression, const Program& program, const DefinitionMap& definitions,
    std::size_t source_parameters, std::size_t logical_binders, const CallBindings& calls,
    const VersionBindings& versions, const OpaqueBindings& opaque) {
    return generation::lower_in_scope(expression, program, definitions, source_parameters, logical_binders, calls,
                                      versions, opaque);
}

} // namespace cppl::obligations
