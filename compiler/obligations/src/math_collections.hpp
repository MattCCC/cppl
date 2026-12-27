#pragma once

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"
#include "library.hpp"
#include "lowering.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::math_collections {

namespace k = kernel;
using source::MathDomain;

// A source-level channel is an abstract value whose two signature entries
// identify the exact key and result types. No generated proposition projects
// either signature entry as an ordinary field.
inline const std::vector<vir::Type>* signature(const vir::Type& type) {
    if (source::math_domain(type.representation.identity) != MathDomain::Lookup ||
        !type.representation.rejection.empty() || !type.refinements.empty())
        return nullptr;
    const auto* value = std::get_if<vir::ValueType>(&type.node);
    return value != nullptr && value->projections.size() == 2 ? &value->projections : nullptr;
}

struct Shape {
    MathDomain family;
    const std::vector<vir::Type>* channels;
    k::Type domain;
    k::Type key;
    k::Type result;
    std::uint32_t slot;
};

inline bool natural(const vir::Type& type) {
    return type.is_domain() && !type.integer_type().is_signed;
}

// Every subset of a finite scalar carrier is finite, including one restricted
// by a refinement. Machine integers and the represented IEEE encodings have
// finite domains. Do not extend this argument to abstract product carriers:
// even a finite signature can have infinitely many opaque representatives.
// Such carriers only need an explicit support to supply a sequence witness.
inline bool finite_scalar_domain(const k::Type& type) {
    return (type.is_integer() && k::is_machine(type.integer_type())) || type.is_float();
}

// Type::operator== deliberately ignores refinement predicates, including in
// components. Observation metadata, unlike a C++ conversion, must agree at
// every verification-level component. Never compare a signature by spelling.
inline bool same_verification_type(const vir::Type& a, const vir::Type& b, unsigned depth = 0) {
    if (depth > 32 || a != b || a.refinements != b.refinements || a.representation.kind != b.representation.kind ||
        a.representation.identity != b.representation.identity || !a.representation.rejection.empty() ||
        !b.representation.rejection.empty())
        return false;
    if (!a.is_value())
        return true;
    const auto& left = std::get<vir::ValueType>(a.node).projections;
    const auto& right = std::get<vir::ValueType>(b.node).projections;
    if (left.size() != right.size())
        return false;
    for (std::size_t i = 0; i < left.size(); ++i)
        if (!same_verification_type(left[i], right[i], depth + 1))
            return false;
    return true;
}

// Only used to decide whether to generate a site; false must mean that the
// membership generator has no obligation. Unknown/deep metadata fails closed.
inline bool requires_membership(const vir::Type& type, unsigned depth = 0) {
    if (depth > 32 || type.is_refined() || natural(type) || source::is_math_collection(type.representation.identity) ||
        source::math_domain(type.representation.identity) == MathDomain::Lookup)
        return true;
    if (!type.is_value())
        return false;
    for (const auto& component : std::get<vir::ValueType>(type.node).projections)
        if (requires_membership(component, depth + 1))
            return true;
    return false;
}

// Validate the full shape once, including map membership/data coherence.
// This also prevents a malformed VIR channel from being treated as an array.
inline std::optional<Shape> shape(const vir::Type& type) {
    const auto family = source::math_domain(type.representation.identity);
    if (!type.representation.rejection.empty())
        return std::nullopt;
    const auto* value = std::get_if<vir::ValueType>(&type.node);
    if (value == nullptr || !source::is_math_collection(type.representation.identity))
        return std::nullopt;
    const auto& channels = value->projections;
    const std::uint32_t slot = family == MathDomain::Set ? 0u : 1u;
    if (channels.size() != slot + 1)
        return std::nullopt;
    const auto* selected = signature(channels[slot]);
    if (selected == nullptr)
        return std::nullopt;
    if (family == MathDomain::Sequence && (!natural(channels[0]) || !natural((*selected)[0]) ||
                                           !channels[0].refinements.empty() || !(*selected)[0].refinements.empty()))
        return std::nullopt;
    if (family != MathDomain::Sequence) {
        const auto* mask = signature(channels[0]);
        if (mask == nullptr || !(*mask)[1].is_boolean() || !(*mask)[1].refinements.empty() ||
            !same_verification_type((*mask)[0], (*selected)[0]))
            return std::nullopt;
    }
    auto domain = core_type(type);
    auto key = core_type((*selected)[0]);
    auto result = core_type((*selected)[1]);
    if (!domain || !key || !result || !domain->is_value())
        return std::nullopt;
    const auto& carrier = std::get<k::ValueType>(domain->node);
    if (carrier.projections.size() != channels.size() || carrier.identity != type.representation.identity)
        return std::nullopt;
    for (std::size_t i = 0; i < channels.size(); ++i) {
        const auto channel = core_type(channels[i]);
        if (!channel || *channel != carrier.projections[i] || !channels[i].refinements.empty())
            return std::nullopt;
        if (family == MathDomain::Sequence && i == 0) {
            if (*channel != k::Type{k::kMathInteger})
                return std::nullopt;
            continue;
        }
        const auto* metadata = std::get_if<k::ValueType>(&channel->node);
        if (!metadata || metadata->identity != source::kMathLookup || metadata->projections.size() != 2 ||
            metadata->projections[0] != *key ||
            metadata->projections[1] != (i == slot ? *result : k::Type{k::kBoolean}))
            return std::nullopt;
    }
    return Shape{family, &channels, std::move(*domain), std::move(*key), std::move(*result), slot};
}

inline k::Proposition nonnegative(k::Term value) {
    return k::predicate(k::Term::primitive(k::PrimOp::LessEqual, k::kMathInteger,
                                           {k::Term::literal(k::kMathInteger, 0), std::move(value)}),
                        true);
}

inline k::Term length(const Shape& shape, const k::Term& subject) {
    return k::Term::project(shape.domain, 0, subject);
}

inline std::optional<k::Term> lookup(const Shape& shape, const k::Term& subject, const k::Term& key,
                                     std::uint32_t slot) {
    if (slot >= shape.channels->size())
        return std::nullopt;
    const auto& metadata = (*shape.channels)[slot];
    auto channel = core_type(metadata);
    if (!channel || !channel->is_value())
        return std::nullopt;
    const auto& sig = std::get<k::ValueType>(channel->node);
    if (sig.identity != source::kMathLookup || sig.projections.size() != 2 || sig.projections[0] != shape.key)
        return std::nullopt;
    auto table = k::Term::project(shape.domain, slot, subject);
    return k::Term::element(std::move(*channel), std::move(table), key);
}

inline std::optional<k::Proposition> guard(const Shape& shape, const k::Term& subject, const k::Term& key) {
    if (shape.family == MathDomain::Sequence) {
        return k::Proposition::conjunction(
            nonnegative(key),
            k::predicate(k::Term::primitive(k::PrimOp::Less, k::kMathInteger, {key, length(shape, subject)}), true));
    }
    if (shape.family == MathDomain::Map) {
        auto contains = lookup(shape, subject, key, 0);
        if (!contains)
            return std::nullopt;
        return k::predicate(*contains, true);
    }
    return std::nullopt;
}

// Does equality of this value involve a mathematical observation? A product
// can contain a proof collection at any depth; treating the whole product as
// a raw carrier equality would distinguish observationally equal members.
inline bool has_observational_equality(const vir::Type& type, unsigned depth = 0) {
    if (depth > 32)
        return true; // force the bounded elaborator to refuse
    if (source::is_math_collection(type.representation.identity))
        return true;
    // A raw internal lookup channel has no source equality, even nested in a
    // product. Force recursive elaboration and reject that malformed type,
    // including the case where it does not carry a ValueType at all.
    if (source::math_domain(type.representation.identity) == MathDomain::Lookup)
        return true;
    if (!type.is_value())
        return false;
    for (const auto& component : std::get<vir::ValueType>(type.node).projections)
        if (has_observational_equality(component, depth + 1))
            return true;
    return false;
}

// Finiteness of source equality classes, not raw abstract representatives.
// A set of a finite carrier is a finite powerset; a map of finite key and
// result carriers is a finite partial-function space. Products and sums can
// inherit this only when their equality is already observational. Ordinary
// opaque records may have infinitely many indistinguishable representatives
// under the core interpretation, and must keep the support witness.
inline bool finite_key_domain_impl(const vir::Type& type, std::size_t& remaining, unsigned depth) {
    if (depth > 32 || remaining == 0 || !type.representation.rejection.empty())
        return false;
    --remaining;
    const auto core = core_type(type);
    if (!core)
        return false;
    if (finite_scalar_domain(*core))
        return true;
    if (source::is_math_collection(type.representation.identity)) {
        const auto collection = shape(type);
        if (!collection || collection->family == MathDomain::Sequence)
            return false;
        const auto* types = signature((*collection->channels)[collection->slot]);
        if (!types || !finite_key_domain_impl((*types)[0], remaining, depth + 1))
            return false;
        return collection->family == MathDomain::Set || finite_key_domain_impl((*types)[1], remaining, depth + 1);
    }
    if (!has_observational_equality(type) || !type.is_value())
        return false;
    const auto kind = type.representation.kind;
    if (kind != source::RepresentationKind::Record && kind != source::RepresentationKind::Array &&
        kind != source::RepresentationKind::Pair && kind != source::RepresentationKind::Tuple &&
        kind != source::RepresentationKind::StdArray && !source::is_sum(kind))
        return false;
    const auto& components = std::get<vir::ValueType>(type.node).projections;
    if (components.empty() || !core->is_value() ||
        std::get<k::ValueType>(core->node).projections.size() != components.size())
        return false;
    for (const auto& component : components)
        if (!finite_key_domain_impl(component, remaining, depth + 1))
            return false;
    return true;
}

inline bool finite_key_domain(const vir::Type& type) {
    std::size_t remaining = 4096;
    return finite_key_domain_impl(type, remaining, 0);
}

// Source equality of mathematical collections is extensional. The opaque
// core carrier itself may have many representatives, so equating its raw
// identities would be an unjustified completeness restriction; adding a
// kernel rule saying they are equal would be unsound for arbitrary models.
// Instead lower Eq of a collection to equality of its declared observations.
// Recursion also handles nested collections, with the same bound as type
// membership. Ordinary modeled values continue to use kernel equality.
inline std::expected<k::Proposition, Failure> equivalent_impl(const vir::Type& type, const k::Term& left,
                                                              const k::Term& right, std::size_t& remaining,
                                                              unsigned depth) {
    const auto fail = [](const char* reason) {
        return std::unexpected(Failure{reason, {}, {}});
    };
    if (depth > 32 || remaining == 0)
        return fail("mathematical equality exceeds the supported complexity");
    --remaining;
    if (!source::is_math_collection(type.representation.identity)) {
        if (source::math_domain(type.representation.identity) == MathDomain::Lookup)
            return fail("internal mathematical lookup channels have no source equality");
        auto base = core_type(type);
        if (!base || !type.representation.rejection.empty())
            return fail("mathematical equality has an unrepresented element type");
        if (!has_observational_equality(type))
            return k::Proposition::equality(*base, left, right);
        if (!type.is_value() || !base->is_value())
            return fail("nonstructural observational equality");
        const auto& components = std::get<vir::ValueType>(type.node).projections;
        const auto& model = std::get<k::ValueType>(base->node).projections;
        if (components.size() != model.size() || components.empty())
            return fail("malformed product containing mathematical observations");
        const auto kind = type.representation.kind;
        // A sum has inactive payloads. Compare the state observation and
        // only the payload selected by that state. Use the same state guard
        // as the ordinary std::get/value/error specification; do not treat
        // an inactive carrier as a source value.
        if (source::is_sum(kind)) {
            if (components.size() < 2 || !model.front().is_integer())
                return fail("malformed sum containing mathematical observations");
            // The variant model represents valueless as the residual of all
            // alternative tests. Several raw tag values may encode it; do
            // not expose a distinction between them through collection keys.
            std::optional<k::Proposition> all;
            const auto conjoin = [&](k::Proposition clause) {
                all = all ? k::Proposition::conjunction(std::move(*all), std::move(clause)) : std::move(clause);
            };
            for (std::size_t i = 1; i < components.size(); ++i) {
                const auto at = static_cast<std::uint32_t>(i);
                auto active = payload_state(kind, *base, at, left);
                auto other = payload_state(kind, *base, at, right);
                if (!active || !other)
                    return fail("a sum payload has no resolved state");
                conjoin(k::Proposition::implication(*active, *other));
                conjoin(k::Proposition::implication(*other, *active));
                auto same = equivalent_impl(components[i], k::Term::project(*base, at, left),
                                            k::Term::project(*base, at, right), remaining, depth + 1);
                if (!same)
                    return same;
                conjoin(k::Proposition::implication(std::move(*active), std::move(*same)));
            }
            if (!all)
                return fail("a sum has no observable state partition");
            return std::move(*all);
        }
        // A runtime sequence has a length-only carrier. Do not infer its
        // equality from that hidden representation.
        if (kind != source::RepresentationKind::Record && kind != source::RepresentationKind::Array &&
            kind != source::RepresentationKind::Pair && kind != source::RepresentationKind::Tuple &&
            kind != source::RepresentationKind::StdArray)
            return fail("observational equality of a nonproduct wrapper is not modeled");
        std::optional<k::Proposition> all;
        for (std::size_t i = 0; i < components.size(); ++i) {
            const auto at = static_cast<std::uint32_t>(i);
            auto same = equivalent_impl(components[i], k::Term::project(*base, at, left),
                                        k::Term::project(*base, at, right), remaining, depth + 1);
            if (!same)
                return same;
            all = all ? k::Proposition::conjunction(std::move(*all), std::move(*same)) : std::move(*same);
        }
        if (!all)
            return fail("malformed product containing mathematical observations");
        return std::move(*all);
    }
    const auto collection = shape(type);
    if (!collection)
        return fail("malformed mathematical collection equality");
    const auto* signature_types = signature((*collection->channels)[collection->slot]);
    if (signature_types == nullptr)
        return fail("malformed mathematical equality signature");
    // The following formulas are under a fresh binder for the key. Outer
    // values must be shifted before observing them, even for nested maps.
    const auto l = k::shift(left, 1);
    const auto r = k::shift(right, 1);
    const auto key = k::Term::variable(k::VarIndex{0});
    if (collection->family == MathDomain::Sequence) {
        auto a = lookup(*collection, l, key, collection->slot);
        auto b = lookup(*collection, r, key, collection->slot);
        auto in_range = guard(*collection, l, key);
        if (!a || !b || !in_range)
            return fail("malformed sequence equality observation");
        auto same = equivalent_impl((*signature_types)[1], *a, *b, remaining, depth + 1);
        if (!same)
            return same;
        auto lengths =
            k::Proposition::equality(k::Type{k::kMathInteger}, length(*collection, left), length(*collection, right));
        return k::Proposition::conjunction(
            std::move(lengths), k::Proposition::for_all(collection->key, k::Proposition::implication(
                                                                             std::move(*in_range), std::move(*same))));
    }
    auto in_left = lookup(*collection, l, key, 0);
    auto in_right = lookup(*collection, r, key, 0);
    if (!in_left || !in_right)
        return fail("malformed set/map membership observation");
    auto presence = k::Proposition::equality(k::Type{k::kBoolean}, *in_left, *in_right);
    if (collection->family == MathDomain::Set)
        return k::Proposition::for_all(collection->key, std::move(presence));
    auto a = lookup(*collection, l, key, collection->slot);
    auto b = lookup(*collection, r, key, collection->slot);
    if (!a || !b)
        return fail("malformed map equality observation");
    auto same = equivalent_impl((*signature_types)[1], *a, *b, remaining, depth + 1);
    if (!same)
        return same;
    // No constraint is imposed on the total core lookup at an absent key.
    // Such an observation is undefined in the source language.
    auto values = k::Proposition::implication(k::predicate(*in_left, true), std::move(*same));
    return k::Proposition::for_all(collection->key,
                                   k::Proposition::conjunction(std::move(presence), std::move(values)));
}

inline std::expected<k::Proposition, Failure> equivalent(const vir::Type& type, const k::Term& left,
                                                         const k::Term& right) {
    std::size_t remaining = 4096;
    return equivalent_impl(type, left, right, remaining, 0);
}

// CXXTYPE-015. A support is itself a sequence. When the source binds
// such a sequence, use its resolved carrier directly. Equal kernel
// projections alone would conflate @N with @Z and erase refinements.
inline std::optional<k::Type> support_sequence(const vir::Type& key, const vir::Existential* listing) {
    if (!listing || listing->binders.empty())
        return std::nullopt;
    const auto& type = listing->binders.front();
    const auto sequence = shape(type);
    if (!sequence || sequence->family != MathDomain::Sequence || !type.refinements.empty())
        return std::nullopt;
    const auto* elements = signature((*sequence->channels)[sequence->slot]);
    if (!elements || !same_verification_type((*elements)[1], key))
        return std::nullopt;
    return sequence->domain;
}

// A finite set/map is supported by a finite sequence of keys. The witness is
// deliberately existential, not an observable enumeration of the collection:
// equality must not distinguish the insertion order of a mathematical set.
// An internal carrier gives the witness a length and a typed total lookup;
// the proposition below only observes the lookup within its finite bounds.
inline std::expected<k::Proposition, Failure> finite_support(const Shape& collection, const vir::Type& key_type,
                                                             const k::Term& subject,
                                                             const std::optional<k::Proposition>& key_member,
                                                             std::size_t& remaining, unsigned depth,
                                                             const std::optional<k::Type>& sequence) {
    if (collection.family == MathDomain::Sequence || depth > 32 || remaining == 0)
        return std::unexpected(Failure{"malformed finite-support request", {}, {}});
    --remaining;
    const auto natural_type = k::Type{k::kMathInteger};
    const auto channel = k::Type::value(std::string(source::kMathLookup), {natural_type, collection.key});
    const auto witness =
        sequence.value_or(k::Type::value(std::string(source::kMathFiniteSupport), {natural_type, channel}));
    // exists witness. len >= 0 /\ forall key. contains(subject,key) ->
    // exists i. 0 <= i < len /\ equivalent(at(witness,i),key)
    const auto length_of = [&](std::uint32_t at) {
        return k::Term::project(witness, 0, k::Term::variable(k::VarIndex{at}));
    };
    const auto i = k::Term::variable(k::VarIndex{0});
    const auto key = k::Term::variable(k::VarIndex{1});
    auto table = k::Term::project(witness, 1, k::Term::variable(k::VarIndex{2}));
    auto observed = k::Term::element(channel, std::move(table), i);
    auto equal = equivalent_impl(key_type, observed, key, remaining, depth + 1);
    if (!equal)
        return equal;
    auto below = k::predicate(k::Term::primitive(k::PrimOp::Less, k::kMathInteger, {i, length_of(2)}), true);
    auto observation = std::move(*equal);
    if (key_member) {
        // The membership predicate was generated under one key binder.
        // Insert the three support binders below the enclosing source scope,
        // then substitute the actual witness observation for that key. Only
        // valid representatives can witness support of a refined domain.
        auto valid = k::instantiate(k::shift(*key_member, 3, 1), observed);
        observation = k::Proposition::conjunction(std::move(valid), std::move(observation));
    }
    auto found = k::Proposition::exists(
        natural_type, k::Proposition::conjunction(
                          nonnegative(i), k::Proposition::conjunction(std::move(below), std::move(observation))));
    auto present = lookup(collection, k::shift(subject, 2), k::Term::variable(k::VarIndex{0}), 0);
    if (!present)
        return std::unexpected(Failure{"malformed finite-support membership channel", {}, {}});
    auto covers = k::Proposition::for_all(collection.key,
                                          k::Proposition::implication(k::predicate(*present, true), std::move(found)));
    // Every in-range entry of a support witness is itself a present key.
    // This is the reverse direction of coverage. It prevents arbitrary extra
    // carrier values in support from being used as collection members.
    const auto support_index = k::Term::variable(k::VarIndex{0});
    const auto support_table = k::Term::project(witness, 1, k::Term::variable(k::VarIndex{1}));
    const auto support_key = k::Term::element(channel, support_table, support_index);
    auto in_collection = lookup(collection, k::shift(subject, 2), support_key, 0);
    if (!in_collection)
        return std::unexpected(Failure{"malformed reverse finite-support membership", {}, {}});
    auto valid_entry = k::predicate(*in_collection, true);
    if (key_member)
        valid_entry = k::Proposition::conjunction(k::instantiate(k::shift(*key_member, 2, 1), support_key),
                                                  std::move(valid_entry));
    const auto bounded = k::Proposition::conjunction(
        nonnegative(support_index),
        k::predicate(k::Term::primitive(k::PrimOp::Less, k::kMathInteger, {support_index, length_of(1)}), true));
    auto exact = k::Proposition::for_all(natural_type, k::Proposition::implication(bounded, std::move(valid_entry)));
    return k::Proposition::exists(
        witness, k::Proposition::conjunction(nonnegative(length_of(0)),
                                             k::Proposition::conjunction(std::move(covers), std::move(exact))));
}

// Collections used as keys denote extensional equivalence classes. Require
// each actual lookup to respect that relation rather than silently treating
// two representatives of the same key as two different keys. This property
// is explicit in the collection's membership predicate. For ordinary keys,
// congruence follows directly from the core's equality elimination rule.
inline std::expected<std::optional<k::Proposition>, Failure> key_congruence(
    const Shape& collection, const vir::Type& key_type, const vir::Type& result_type, const k::Term& subject,
    const std::optional<k::Proposition>& key_member, std::size_t& remaining, unsigned depth) {
    if (!has_observational_equality(key_type))
        return std::optional<k::Proposition>{};
    if (collection.family == MathDomain::Sequence || depth > 32 || remaining == 0)
        return std::unexpected(Failure{"malformed collection-key congruence request", {}, {}});
    --remaining;
    const auto l = k::Term::variable(k::VarIndex{1});
    const auto r = k::Term::variable(k::VarIndex{0});
    const auto value = k::shift(subject, 2);
    auto same_key = equivalent_impl(key_type, l, r, remaining, depth + 1);
    if (!same_key)
        return std::unexpected(same_key.error());
    auto left_present = lookup(collection, value, l, 0);
    auto right_present = lookup(collection, value, r, 0);
    if (!left_present || !right_present)
        return std::unexpected(Failure{"malformed collection-key presence channel", {}, {}});
    auto consequent = k::Proposition::equality(k::Type{k::kBoolean}, *left_present, *right_present);
    if (collection.family == MathDomain::Map) {
        auto a = lookup(collection, value, l, collection.slot);
        auto b = lookup(collection, value, r, collection.slot);
        if (!a || !b)
            return std::unexpected(Failure{"malformed collection-key data channel", {}, {}});
        auto same = equivalent_impl(result_type, *a, *b, remaining, depth + 1);
        if (!same)
            return std::unexpected(same.error());
        consequent = k::Proposition::conjunction(
            std::move(consequent), k::Proposition::implication(k::predicate(*left_present, true), std::move(*same)));
    }
    auto equivalent_keys = std::move(*same_key);
    if (key_member) {
        // Source equality is on valid inhabitants of the declared key type,
        // not every raw carrier value. An invalid but observationally equal
        // representative must not be forced into the set/map. The separate
        // present-key invariant still rejects every invalid actual key.
        auto left_member = k::shift(*key_member, 1);
        auto right_member = k::shift(*key_member, 1, 1);
        equivalent_keys = k::Proposition::conjunction(
            std::move(left_member), k::Proposition::conjunction(std::move(right_member), std::move(equivalent_keys)));
    }
    return std::optional<k::Proposition>{k::Proposition::for_all(
        collection.key, k::Proposition::for_all(collection.key, k::Proposition::implication(std::move(equivalent_keys),
                                                                                            std::move(consequent))))};
}

struct Access {
    const vir::Expr* subject;
    const vir::Expr* key;
    Shape collection;
    bool partial;
    const vir::Type* key_type;
    const vir::Type* result_type;
};

inline std::optional<Access> access(const vir::Expr& expression) {
    const auto* element = std::get_if<vir::Element>(&expression.node);
    if (element == nullptr || element->operands.size() != 2)
        return std::nullopt;
    const auto& channel = element->operands[0];
    const auto* selected = std::get_if<vir::Projection>(&channel.node);
    const auto* sig = signature(channel.type);
    if (selected == nullptr || selected->operands.size() != 1 || sig == nullptr)
        return std::nullopt;
    const auto& subject = selected->operands[0];
    auto collection = shape(subject.type);
    if (!collection || selected->index >= collection->channels->size() ||
        !same_verification_type(channel.type, (*collection->channels)[selected->index]) ||
        (*sig)[0] != element->operands[1].type || !same_verification_type((*sig)[1], expression.type))
        return std::nullopt;
    const auto key = core_type(element->operands[1].type);
    const auto result = core_type(expression.type);
    const auto declared = core_type((*sig)[1]);
    if (!key || *key != collection->key || !result || !declared || *result != *declared ||
        !element->operands[1].type.representation.rejection.empty())
        return std::nullopt;
    // The only readable channels are the declared membership and data slots.
    if (collection->family == MathDomain::Sequence && selected->index != 1)
        return std::nullopt;
    const bool partial = collection->family != MathDomain::Set && selected->index == 1;
    return Access{&subject, &element->operands[1], std::move(*collection), partial, &(*sig)[0], &(*sig)[1]};
}

// A length is an observation too. Its natural membership is owed at the
// point of formation, even if the collection arose through another access.
inline const vir::Expr* length_subject(const vir::Expr& expression) {
    const auto* projected = std::get_if<vir::Projection>(&expression.node);
    if (projected == nullptr || projected->index != 0 || projected->operands.size() != 1)
        return nullptr;
    const auto& subject = projected->operands.front();
    // Keep malformed sequence projections on the definedness path so they
    // are refused by shape(), rather than silently treated as a regular field.
    return source::math_domain(subject.type.representation.identity) == MathDomain::Sequence ? &subject : nullptr;
}

} // namespace cppl::obligations::detail::math_collections
