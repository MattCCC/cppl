// Stating a function's contract: its obligations, the refinements its
// parameters and result carry, and the calls each path makes.

#include "contracts_conditions.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "generate_detail.hpp"
#include "library.hpp"
#include "lowering.hpp"
#include "math_collections.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations::detail {

using contracts::close;
using contracts::Conditions;
using contracts::postcondition_at;

namespace contracts {

// Reconstruct the resolved operations in VIR. The ordinary lowering and
// definedness passes then see exactly the same conversions, guards and
// arithmetic as in a proposition. Index arguments introduce no runtime code.
std::optional<vir::Expr> index_expression(const Program& program, const source::BoundIndex& term,
                                          std::size_t& remaining, const IndexApplications* applications,
                                          unsigned depth) {
    using Op = source::IndexOperation;
    if (depth >= 128 || remaining == 0 || !term.width || term.width > 64 ||
        (term.boolean && (term.is_signed || term.width != 1)) ||
        ((term.operation == Op::GuardedCall) != !term.callee.empty()) ||
        (term.operation != Op::Parameter && term.parameter != 0) ||
        (term.operation != Op::Literal && term.literal != 0))
        return std::nullopt;
    --remaining;
    vir::Expr expression;
    expression.type = term.boolean ? vir::Type::boolean() : vir::Type::integer(term.width, term.is_signed);
    std::vector<vir::Expr> operands;
    for (const auto& operand : term.operands) {
        if (operand.slot != term.slot)
            return std::nullopt;
        auto inner = index_expression(program, operand, remaining, applications, depth + 1);
        if (!inner)
            return std::nullopt;
        operands.push_back(std::move(*inner));
    }
    vir::BinaryOp binary{};
    switch (term.operation) {
        case Op::GuardedCall: {
            expression.id.value = 0;
            if (const auto* characterized = program.characterization(term.callee)) {
                if (!applications || characterized->contract >= program.contracts.size())
                    return std::nullopt;
                const auto& contract = program.contracts[characterized->contract];
                if (core_type(expression.type) != contract.result || operands.size() != contract.parameters.size())
                    return std::nullopt;
                for (std::size_t i = 0; i < operands.size(); ++i)
                    if (core_type(operands[i].type) != contract.parameters[i])
                        return std::nullopt;
                for (std::size_t i = 0; i < applications->terms.size(); ++i) {
                    if (*applications->terms[i] == term) {
                        expression.id.value = static_cast<std::uint32_t>(i + 1);
                        expression.node = vir::Call{{term.callee}, contract.name, std::move(operands)};
                        return expression;
                    }
                }
                return std::nullopt;
            }
            const auto* applied = program.guarded_definition(term.callee);
            if (!applied || applied->characterized || applied->parameters.size() != operands.size())
                return std::nullopt;
            for (std::size_t i = 0; i < operands.size(); ++i)
                if (core_type(operands[i].type) != applied->parameters[i])
                    return std::nullopt;
            const auto* definition = program.context.lookup(applied->definition);
            if (!definition || core_type(expression.type) != definition->result)
                return std::nullopt;
            expression.node = vir::Call{{term.callee}, applied->name, std::move(operands)};
            return expression;
        }
        case Op::Parameter:
            if (!operands.empty())
                return std::nullopt;
            expression.node = vir::ParameterRef{term.parameter, {}};
            return expression;
        case Op::Literal:
            if (!operands.empty())
                return std::nullopt;
            expression.node = vir::IntLiteral{term.literal};
            return expression;
        case Op::Cast:
        case Op::Convert:
            if (operands.size() != 1 || term.boolean)
                return std::nullopt;
            expression.node = vir::Conversion{std::move(operands), term.operation == Op::Cast};
            return expression;
        case Op::Minus:
            if (operands.size() != 1)
                return std::nullopt;
            expression.node = vir::Minus{std::move(operands)};
            return expression;
        case Op::Negate:
            if (operands.size() != 1)
                return std::nullopt;
            expression.node = vir::Negation{std::move(operands)};
            return expression;
        case Op::Select:
            if (operands.size() != 3)
                return std::nullopt;
            expression.node = vir::Conditional{std::move(operands)};
            return expression;
        case Op::Add:
            binary = vir::BinaryOp::Add;
            break;
        case Op::Sub:
            binary = vir::BinaryOp::Sub;
            break;
        case Op::Mul:
            binary = vir::BinaryOp::Mul;
            break;
        case Op::Div:
            binary = vir::BinaryOp::Div;
            break;
        case Op::Rem:
            binary = vir::BinaryOp::Rem;
            break;
        case Op::Equal:
            binary = vir::BinaryOp::Equal;
            break;
        case Op::NotEqual:
            binary = vir::BinaryOp::NotEqual;
            break;
        case Op::Less:
            binary = vir::BinaryOp::Less;
            break;
        case Op::LessEqual:
            binary = vir::BinaryOp::LessEqual;
            break;
        case Op::Greater:
            binary = vir::BinaryOp::Greater;
            break;
        case Op::GreaterEqual:
            binary = vir::BinaryOp::GreaterEqual;
            break;
        case Op::And:
            binary = vir::BinaryOp::And;
            break;
        case Op::Or:
            binary = vir::BinaryOp::Or;
            break;
        case Op::BitAnd:
            binary = vir::BinaryOp::BitAnd;
            break;
        case Op::BitOr:
            binary = vir::BinaryOp::BitOr;
            break;
        case Op::BitXor:
            binary = vir::BinaryOp::BitXor;
            break;
        case Op::ShiftLeft:
        case Op::ShiftLeftCxx20:
            binary = vir::BinaryOp::ShiftLeft;
            break;
        case Op::ShiftRight:
        case Op::ShiftRightCxx20:
            binary = vir::BinaryOp::ShiftRight;
            break;
        default:
            return std::nullopt;
    }
    if (operands.size() != 2)
        return std::nullopt;
    const bool every_operand = term.operation == Op::ShiftLeftCxx20 || term.operation == Op::ShiftRightCxx20;
    expression.node = vir::Binary{binary, std::move(operands), every_operand};
    return expression;
}

struct IndexScope {
    const IndexLowerer* parameters;
    const IndexApplications* applications;
    std::size_t binders;
    const vir::Existential* listing;
};

static std::expected<kernel::Term, Failure> bound_argument(const Program& program, const source::BoundIndex& binding,
                                                           const kernel::Type& target, const IndexScope& lower,
                                                           unsigned keys, std::size_t& remaining,
                                                           std::optional<kernel::Proposition>& domains) {
    if (!lower.parameters || !target.is_integer() || !kernel::is_machine(target.integer_type()) || binding.width == 0 ||
        binding.width > 64 || (binding.boolean && (binding.width != 1 || binding.is_signed)))
        return std::unexpected(Failure{"unresolved collection index (SPEC.md DEP-006)", {}, {}});
    const auto to = target.integer_type();
    const bool signed_to = to.signedness == kernel::Signedness::Signed;
    if (binding.width > to.width || (binding.is_signed && !signed_to) ||
        (!binding.is_signed && signed_to && binding.width == to.width))
        return std::unexpected(Failure{"lossy collection index conversion (SPEC.md DEP-006)", {}, {}});
    const auto* applications = lower.applications;
    if (applications && !applications->guards)
        return std::unexpected(Failure{"missing clause application guards (SPEC.md SPECEXPR-006)", {}, {}});
    auto expression = index_expression(program, binding, remaining, applications);
    if (!expression)
        return std::unexpected(Failure{"malformed collection index expression (SPEC.md DEP-006)", {}, {}});
    const DefinitionMap definitions;
    const auto& guards = applications ? *applications->guards : program.guarded;
    const TermLowerer read = [&](const vir::Expr& expr) {
        generation::TermLowering lowering(definitions, lower.binders, applications ? &applications->calls : nullptr);
        return lowering.reading_indices(*lower.parameters).applying(guards).lower(expr);
    };
    auto parameter = read(*expression);
    if (parameter) {
        auto required = definedness_of(*expression, read, &guards, &program);
        if (!required)
            return std::unexpected(required.error());
        domains = conjoined(std::move(domains), std::move(*required));
    }
    if (!parameter)
        return parameter;
    // The lowerer reads the surrounding scope. Each synthetic lookup
    // binder pushed since then is younger than the index parameter.
    auto term = kernel::shift(*parameter, keys);
    if (binding.width != to.width || binding.is_signed != signed_to)
        return kernel::Term::primitive(kernel::PrimOp::Convert, to, {std::move(term)});
    return term;
}

static std::expected<std::optional<kernel::Proposition>, Failure> membership_impl(
    const Program& program, const vir::Type& type, const kernel::Term& value, std::size_t& remaining, unsigned depth,
    const IndexScope& lower, unsigned keys, std::optional<kernel::Proposition>& domains) {
    // One shared budget bounds nested collection/aggregate membership. Do not
    // silently discard any predicate once the budget is exhausted.
    if (depth > 32 || remaining == 0)
        return std::unexpected(Failure{"verification type membership exceeds the supported complexity", {}, {}});
    --remaining;
    std::optional<kernel::Proposition> required;
    const auto conjoin = [&required](kernel::Proposition next) {
        required = required.has_value() ? kernel::Proposition::conjunction(std::move(*required), std::move(next))
                                        : std::move(next);
    };
    // `@N` is the core's integers at their nonnegative values (SPEC.md CXXTYPE-012),
    // so a value of it is one of them that is at least 0.
    if (type.is_domain() && !type.integer_type().is_signed) {
        conjoin(kernel::predicate(kernel::Term::primitive(kernel::PrimOp::LessEqual, kernel::kMathInteger,
                                                          {kernel::Term::literal(kernel::kMathInteger, 0), value}),
                                  true));
    }
    if (source::is_math_collection(type.representation.identity)) {
        // A mathematical sequence has a natural length. Every in-range
        // element (and every present mapped value) must inhabit its declared
        // verification type. This is quantified over keys, not a finite
        // list of the indices encountered by the producer.
        const auto collection = math_collections::shape(type);
        if (!collection)
            return std::unexpected(Failure{"malformed mathematical collection type", {}, {}});
        if (collection->family == source::MathDomain::Sequence)
            conjoin(math_collections::nonnegative(math_collections::length(*collection, value)));
        const auto* signature = math_collections::signature((*collection->channels)[collection->slot]);
        if (signature == nullptr)
            return std::unexpected(Failure{"malformed mathematical lookup type", {}, {}});
        const auto subject = kernel::shift(value, 1);
        const auto key = kernel::Term::variable(kernel::VarIndex{0});
        std::optional<kernel::Proposition> key_member;
        if (collection->family != source::MathDomain::Sequence) {
            // Generate the exact declared key membership once, under a
            // single key binder. Support and congruence relocate this same
            // predicate, rather than inventing unrelated admission rules.
            auto membership =
                membership_impl(program, (*signature)[0], key, remaining, depth + 1, lower, keys + 1, domains);
            if (!membership)
                return membership;
            key_member = std::move(*membership);
            // Finiteness of a subset of a finite source equality quotient
            // is automatic, including finite powersets/partial functions.
            // Keep support for infinite and opaque carriers. Key validity and
            // congruence remain mandatory in either case.
            const auto sequence = math_collections::support_sequence((*signature)[0], lower.listing);
            if (sequence || !math_collections::finite_key_domain((*signature)[0])) {
                auto finite = math_collections::finite_support(*collection, (*signature)[0], value, key_member,
                                                               remaining, depth + 1, sequence);
                if (!finite)
                    return std::unexpected(finite.error());
                conjoin(std::move(*finite));
            }
            auto congruence = math_collections::key_congruence(*collection, (*signature)[0], (*signature)[1], value,
                                                               key_member, remaining, depth + 1);
            if (!congruence)
                return std::unexpected(congruence.error());
            if (*congruence)
                conjoin(std::move(**congruence));
        }
        // For sets/maps, no key outside the declared verification domain is
        // present. Quantify over the *erased* key carrier, including invalid
        // refinement values, so no invalid key is hidden by a binder premise.
        std::optional<kernel::Proposition> held;
        if (collection->family == source::MathDomain::Sequence) {
            held = math_collections::guard(*collection, subject, key);
        } else {
            auto contains = math_collections::lookup(*collection, subject, key, 0);
            if (contains)
                held = kernel::predicate(*contains, true);
        }
        if (!held)
            return std::unexpected(Failure{"malformed mathematical collection membership channel", {}, {}});
        std::optional<kernel::Proposition> members = std::move(key_member);
        if (collection->family != source::MathDomain::Set) {
            auto selected = math_collections::lookup(*collection, subject, key, collection->slot);
            if (!selected)
                return std::unexpected(Failure{"malformed mathematical collection value channel", {}, {}});
            auto value_member =
                membership_impl(program, (*signature)[1], *selected, remaining, depth + 1, lower, keys + 1, domains);
            if (!value_member)
                return value_member;
            members = conjoined(std::move(members), std::move(*value_member));
        }
        if (members)
            conjoin(kernel::Proposition::for_all(
                collection->key, kernel::Proposition::implication(std::move(*held), std::move(*members))));
    } else if (source::math_domain(type.representation.identity) == source::MathDomain::Lookup) {
        // A channel is internal metadata, not a first-class source binder.
        return std::unexpected(Failure{"a mathematical lookup channel cannot be a source value", {}, {}});
    } else if (type.is_value() && source::is_sum(type.representation.kind)) {
        const auto domain = core_type(type);
        const auto& components = std::get<vir::ValueType>(type.node).projections;
        if (!domain || !domain->is_value() || components.size() < 2 ||
            std::get<kernel::ValueType>(domain->node).projections.size() != components.size())
            return std::unexpected(Failure{"malformed sum verification type", {}, {}});
        for (std::size_t i = 1; i < components.size(); ++i) {
            const auto at = static_cast<std::uint32_t>(i);
            auto active = payload_state(type.representation.kind, *domain, at, value);
            if (!active)
                return std::unexpected(Failure{"sum payload has no resolved state", {}, {}});
            auto inner = membership_impl(program, components[i], kernel::Term::project(*domain, at, value), remaining,
                                         depth + 1, lower, keys, domains);
            if (!inner)
                return inner;
            if (*inner)
                conjoin(kernel::Proposition::implication(std::move(*active), std::move(**inner)));
        }
    } else if (type.is_value()) {
        const auto& projections = std::get<vir::ValueType>(type.node).projections;
        for (std::size_t index = 0; index < projections.size(); ++index) {
            const std::optional<kernel::Type> domain = core_type(type);
            const std::optional<kernel::Type> component = core_type(projections[index]);
            if (!domain || !domain->is_value() || !component) {
                return std::unexpected(
                    Failure{"a component of a verification type has no core representation", {}, {}});
            }
            auto inner = membership_impl(program, projections[index],
                                         kernel::Term::project(*domain, static_cast<std::uint32_t>(index), value),
                                         remaining, depth + 1, lower, keys, domains);
            if (!inner) {
                return inner;
            }
            if (inner->has_value()) {
                conjoin(std::move(**inner));
            }
        }
    }
    for (const vir::Refinement& refinement : type.refinements) {
        const RefinementPredicate* stated =
            program.refinement(refinement.identity.empty() ? refinement.name : refinement.identity);
        if (stated == nullptr || stated->parameters.empty()) {
            return std::unexpected(Failure{"refinement '" + refinement.name + "' has no resolved predicate", {}, {}});
        }
        // Indices first, then the value: the order the predicate binds them in.
        if (refinement.arguments.size() >= stated->parameters.size() ||
            refinement.bindings.size() != stated->parameters.size() - 1 - refinement.arguments.size()) {
            return std::unexpected(
                Failure{"refinement '" + refinement.name + "' has unresolved or mismatched indices", {}, {}});
        }
        std::vector<kernel::Term> arguments;
        arguments.reserve(stated->parameters.size());
        std::size_t bound = 0;
        for (std::size_t index = 0; index + 1 < stated->parameters.size(); ++index) {
            if (bound < refinement.bindings.size() && refinement.bindings[bound].slot == index) {
                auto term = bound_argument(program, refinement.bindings[bound++], stated->parameters[index], lower,
                                           keys, remaining, domains);
                if (!term)
                    return std::unexpected(term.error());
                arguments.push_back(std::move(*term));
                continue;
            }
            if (index - bound >= refinement.arguments.size())
                return std::unexpected(Failure{"invalid collection index order (SPEC.md DEP-006)", {}, {}});
            const auto& argument = refinement.arguments[index - bound];
            const auto magnitude = static_cast<kernel::Wide>(argument.magnitude());
            const auto exact = argument.negative() ? -magnitude : magnitude;
            if (!stated->parameters[index].is_integer() ||
                !kernel::is_representable(stated->parameters[index].integer_type(), exact)) {
                return std::unexpected(Failure{
                    "refinement '" + refinement.name + "' has an invalid index value " + argument.text(), {}, {}});
            }
            arguments.push_back(kernel::Term::literal(stated->parameters[index].integer_type(), exact));
        }
        // A narrow bit-field carries its storage type and names the same
        // predicate as the declared member. State that predicate on the
        // losslessly widened value, after the independent store obligation.
        // SPEC: DECLCOVER-011, REFINE-055, REFINE-060.
        const auto stored = core_type(type);
        const auto& declared = stated->parameters.back();
        if (!stored)
            return std::unexpected(Failure{"refined storage has no core type", {}, {}});
        if (*stored == declared) {
            arguments.push_back(value);
        } else {
            if (!stored->is_integer() || !declared.is_integer() || !kernel::is_machine(stored->integer_type()) ||
                !kernel::is_machine(declared.integer_type()) ||
                stored->integer_type().signedness != declared.integer_type().signedness ||
                stored->integer_type().width >= declared.integer_type().width) {
                return std::unexpected(
                    Failure{"storage does not match the base of refinement '" + refinement.name + "'", {}, {}});
            }
            arguments.push_back(kernel::Term::primitive(kernel::PrimOp::Convert, declared.integer_type(), {value}));
        }
        auto expanded = kernel::lowering::open_membership(program.context, stated->parameters, stated->predicate,
                                                          arguments, stated->index_requirements);
        if (!expanded)
            return std::unexpected(Failure{expanded.error().detail, {}, {}});
        if (expanded->domain) {
            auto domain = std::move(*expanded->domain);
            if (keys == 0) {
                conjoin(std::move(domain));
            } else {
                // DEP-006. The index must be valid in the enclosing scope,
                // even if no key is present. Verify that removing the lookup
                // binders is reversible before moving this obligation out.
                auto outer = domain;
                for (unsigned i = 0; i < keys; ++i)
                    outer = kernel::instantiate(outer, kernel::Term::variable(kernel::VarIndex{0}));
                if (kernel::shift(outer, keys) != domain)
                    return std::unexpected(
                        Failure{"a collection index domain depends on a lookup (SPEC.md DEP-006)", {}, {}});
                domains = conjoined(std::move(domains), std::move(outer));
            }
        }
        conjoin(std::move(expanded->member));
    }
    return required;
}

std::expected<std::optional<kernel::Proposition>, Failure> membership(
    const Program& program, const vir::Type& type, const kernel::Term& value, const IndexLowerer* lower,
    std::optional<kernel::Proposition>* domains, const IndexApplications* applications, std::size_t binders,
    const vir::Existential* listing) {
    std::size_t remaining = 4096;
    std::optional<kernel::Proposition> required;
    auto member =
        membership_impl(program, type, value, remaining, 0, {lower, applications, binders, listing}, 0, required);
    if (!member)
        return member;
    if (domains) {
        *domains = std::move(required);
        return member;
    }
    return conjoined(std::move(required), std::move(*member));
}

} // namespace contracts

} // namespace cppl::obligations::detail
