// SPEC: CXXTYPE-006, CXXTYPE-015, CXXTYPE-016
// Inspect the whole premise a binder gets, including its quantifier scopes.
// A law over the elements it happens to read cannot test finite support.
#include "contracts_conditions.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/math_domain.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {
namespace k = cppl::kernel;
namespace v = cppl::vir;
namespace source = cppl::source;
using cppl::obligations::detail::contracts::membership;
using P = k::Proposition;

v::Type carrier(std::string_view identity, std::vector<v::Type> fields) {
    auto result = v::Type::value();
    result.representation.identity = identity;
    result.node = v::ValueType{std::move(fields)};
    return result;
}

k::Term variable(std::uint32_t index) {
    return k::Term::variable(k::VarIndex{index});
}

P natural(k::Term value) {
    return k::predicate(k::Term::primitive(k::PrimOp::LessEqual, k::kMathInteger,
                                           {k::Term::literal(k::kMathInteger, 0), std::move(value)}),
                        true);
}

P below(const k::Term& index, const k::Term& length) {
    return k::predicate(k::Term::primitive(k::PrimOp::Less, k::kMathInteger, {index, length}), true);
}

P in_range(const k::Term& index, const k::Term& length) {
    return P::conjunction(natural(index), below(index, length));
}

k::Type lookup(const k::Type& result) {
    return k::Type::value(std::string(source::kMathLookup), {k::Type{k::kMathInteger}, result});
}

k::Term at(const k::Type& domain, const k::Type& channel, std::uint32_t slot, const k::Term& object,
           const k::Term& key) {
    return k::Term::element(channel, k::Term::project(domain, slot, object), key);
}

// The support must cover every key and every entry of the support must
// be a valid, present key. Enumeration order and duplicates are irrelevant.
P exact_support(const k::Type& collection, std::string_view identity = source::kMathFiniteSupport) {
    const k::Type integer{k::kMathInteger};
    const auto keys = lookup(integer);
    const auto support = k::Type::value(std::string(identity), {integer, keys});
    const auto present = [&](const k::Term& key) {
        // Both uses are under two binders below the collection.
        return k::predicate(at(collection, lookup(k::Type{k::kBoolean}), 0, variable(2), key), true);
    };
    const auto length = [&](std::uint32_t depth) {
        return k::Term::project(support, 0, variable(depth));
    };
    // Under the support, the universal key and the existential index.
    const auto index = variable(0);
    const auto candidate = at(support, keys, 1, variable(2), index);
    const auto matches = P::conjunction(natural(candidate), P::equality(integer, candidate, variable(1)));
    const auto found =
        P::exists(integer, P::conjunction(natural(index), P::conjunction(below(index, length(2)), matches)));
    const auto covers = P::for_all(integer, P::implication(present(variable(0)), found));
    // Under just the support and a universal index.
    const auto entry = at(support, keys, 1, variable(1), index);
    const auto valid = P::conjunction(natural(entry), present(entry));
    const auto exact = P::for_all(integer, P::implication(in_range(index, length(1)), valid));
    return P::exists(support, P::conjunction(natural(length(0)), P::conjunction(covers, exact)));
}
} // namespace

// SPEC: DEP-006, DEP-007. Membership needs the fixed value of each
// index in the binder's own scope and at the declared width.
CPPL_TEST(collection_index_requires_its_slot_scope_and_exact_conversion) {
    const k::Type word{k::IntType{32, k::Signedness::Unsigned}};
    cppl::obligations::Program program;
    program.refinements.push_back({"Same", {word, word, word}, P::equality(word, variable(2), variable(0))});
    auto element = v::Type::integer(32, false);
    element.refinements.push_back({"Same", {}, {}, {{0, 0, 32, false, false}, {1, 1, 32, false, false}}});
    const auto n = v::Type::integer(0, false);
    const auto sequence = [&] {
        return carrier(source::kMathSequence, {n, carrier(source::kMathLookup, {n, element})});
    };
    const cppl::obligations::detail::contracts::IndexLowerer lower = [](const v::Expr&) {
        return variable(2);
    };
    const auto generate = [&] {
        return membership(program, sequence(), variable(0), &lower);
    };
    CPPL_CHECK(generate().has_value());
    CPPL_CHECK(!membership(program, sequence(), variable(0)));
    auto& binding = element.refinements.front().bindings.back();
    binding.slot = 0;
    CPPL_CHECK(!generate());
    binding.slot = 1;
    binding.is_signed = true;
    CPPL_CHECK(!generate());
    binding.is_signed = false;
    binding.width = 64;
    CPPL_CHECK(!generate());
    binding.width = 0;
    CPPL_CHECK(!generate());
    binding.width = 32;
    const auto original = binding;
    binding.operation = source::IndexOperation::Add;
    binding.parameter = 0;
    binding.operands.push_back(original);
    CPPL_CHECK(!generate());
    binding.operands.push_back(original);
    CPPL_CHECK(generate().has_value());
    binding.operands.back().slot = 0;
    CPPL_CHECK(!generate());
    binding = original;
    binding.literal = 1;
    CPPL_CHECK(!generate());
    binding = original;
    auto& requirements = program.refinements.front().index_requirements;
    requirements = P::equality(word, variable(2), variable(1));
    std::optional<P> domains;
    const auto member = membership(program, sequence(), variable(0), &lower, &domains);
    CPPL_CHECK(member && *member);
    CPPL_CHECK(domains == P::equality(word, variable(2), variable(2)));
    const auto charged = generate();
    CPPL_CHECK(charged && domains && member && *member && *charged == P::conjunction(*domains, **member));
    // A forged requirement reading the selected element cannot move
    // outside the lookup binder.
    requirements = P::equality(word, variable(1), variable(0));
    CPPL_CHECK(!generate());
}

CPPL_TEST(natural_keys_have_exact_finite_support_and_present_values_have_their_declared_type) {
    const auto n = v::Type::integer(0, false);
    const auto mask = carrier(source::kMathLookup, {n, v::Type::boolean()});
    const auto values = carrier(source::kMathLookup, {n, n});
    const k::Type integer{k::kMathInteger};
    const auto contains = lookup(k::Type{k::kBoolean});
    const auto set = carrier(source::kMathSet, {mask});
    const auto map = carrier(source::kMathMap, {mask, values});
    for (const auto& type : {set, map}) {
        const auto generated = membership({}, type, variable(0));
        CPPL_CHECK(generated && generated->has_value());
        const bool mapped = type.representation.identity == source::kMathMap;
        std::vector<k::Type> fields{contains};
        if (mapped)
            fields.push_back(lookup(integer));
        const auto domain = k::Type::value(type.representation.identity, std::move(fields));
        const auto key = variable(0);
        const auto present = k::predicate(at(domain, contains, 0, variable(1), key), true);
        auto members = natural(key);
        if (mapped) {
            const auto value = at(domain, lookup(integer), 1, variable(1), key);
            members = P::conjunction(std::move(members), natural(value));
        }
        const auto valid = P::for_all(integer, P::implication(present, members));
        CPPL_CHECK(*generated == P::conjunction(exact_support(domain), valid));
        const auto listing = [&](const v::Type& element) {
            const auto sequence = carrier(source::kMathSequence, {n, carrier(source::kMathLookup, {n, element})});
            const v::Existential binder{{sequence}, {}};
            return membership({}, type, variable(0), nullptr, nullptr, nullptr, 0, &binder);
        };
        const auto enumerated = listing(n);
        CPPL_CHECK(enumerated && *enumerated == P::conjunction(exact_support(domain, source::kMathSequence), valid));
        // The underlying kernel integer alone cannot identify a source key.
        const auto signed_elements = listing(v::Type::integer(0, true));
        CPPL_CHECK(signed_elements && *signed_elements == *generated);
        auto refined = n;
        refined.refinements.push_back({"Positive", {}, {}, {}});
        const auto restricted = listing(refined);
        CPPL_CHECK(restricted && *restricted == *generated);
    }
}

CPPL_TEST(a_sequence_owes_its_length_and_exactly_the_elements_inside_it) {
    const auto n = v::Type::integer(0, false);
    const auto sequence = carrier(source::kMathSequence, {n, carrier(source::kMathLookup, {n, n})});
    const auto generated = membership({}, sequence, variable(0));
    CPPL_CHECK(generated && generated->has_value());
    const k::Type integer{k::kMathInteger};
    const auto channel = lookup(integer);
    const auto domain = k::Type::value(sequence.representation.identity, {integer, channel});
    const auto length = [&](std::uint32_t depth) {
        return k::Term::project(domain, 0, variable(depth));
    };
    const auto valid = natural(at(domain, channel, 1, variable(1), variable(0)));
    const auto elements = P::for_all(integer, P::implication(in_range(variable(0), length(1)), valid));
    CPPL_CHECK(*generated == P::conjunction(natural(length(0)), elements));
}

CPPL_TEST(lookup_channels_cannot_escape_or_disagree_about_the_source_key) {
    const auto n = v::Type::integer(0, false);
    const auto z = v::Type::integer(0, true);
    const auto mask = carrier(source::kMathLookup, {n, v::Type::boolean()});
    const auto inconsistent = carrier(source::kMathLookup, {z, n});
    // @N and @Z share a kernel type, but differ in their source domain.
    CPPL_CHECK(!membership({}, mask, variable(0)));
    CPPL_CHECK(!membership({}, carrier(source::kMathMap, {mask, inconsistent}), variable(0)));
    CPPL_CHECK(!membership({}, carrier(source::kMathSequence, {n, inconsistent}), variable(0)));
    CPPL_CHECK(!membership({}, carrier(source::kMathSet, {mask, mask}), variable(0)));
}
