// Stating a function's contract: its obligations, the refinements its
// parameters and result carry, and the calls each path makes.

#include "contracts_conditions.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "library.hpp"
#include "lowering.hpp"
#include "math_collections.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

namespace cppl::obligations::detail {

using contracts::close;
using contracts::Conditions;
using contracts::postcondition_at;
using contracts::specialize;

namespace contracts {

static std::expected<std::optional<kernel::Proposition>, Failure> membership_impl(
    const Program& program, const vir::Type& type, const kernel::Term& value, std::size_t& remaining, unsigned depth) {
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
            auto membership = membership_impl(program, (*signature)[0], key, remaining, depth + 1);
            if (!membership)
                return membership;
            key_member = std::move(*membership);
            // Finiteness of a subset of a finite source equality quotient
            // is automatic, including finite powersets/partial functions.
            // Keep support for infinite and opaque carriers. Key validity and
            // congruence remain mandatory in either case.
            if (!math_collections::finite_key_domain((*signature)[0])) {
                auto finite = math_collections::finite_support(*collection, (*signature)[0], value, key_member,
                                                               remaining, depth + 1);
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
            auto value_member = membership_impl(program, (*signature)[1], *selected, remaining, depth + 1);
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
                                         depth + 1);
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
                                         remaining, depth + 1);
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
        if (refinement.arguments.size() + 1 != stated->parameters.size()) {
            return std::unexpected(
                Failure{"refinement '" + refinement.name + "' has unresolved or mismatched indices", {}, {}});
        }
        std::vector<kernel::Term> arguments;
        arguments.reserve(stated->parameters.size());
        for (std::size_t index = 0; index < refinement.arguments.size(); ++index) {
            const auto& argument = refinement.arguments[index];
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
        if (stated->index_requirements)
            conjoin(specialize(*stated->index_requirements, stated->parameters, arguments));
        conjoin(specialize(stated->predicate, stated->parameters, arguments));
    }
    return required;
}

std::expected<std::optional<kernel::Proposition>, Failure> membership(const Program& program, const vir::Type& type,
                                                                      const kernel::Term& value) {
    std::size_t remaining = 4096;
    return membership_impl(program, type, value, remaining, 0);
}

} // namespace contracts

} // namespace cppl::obligations::detail
