#pragma once

// SPEC: DEP-007 TERMINATION-002 SOUND-001
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/fuzz.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <ranges>
#include <span>
#include <utility>
#include <vector>

namespace cppl::testing {
enum class DefinitionVerdict : std::uint8_t { Proven, Rejected, Refused };

// Cross-check staged, direct and deferred application under three different
// outer binders. The flag may disappear and Element permits any integer key.
template <class Observe> void exercise_collection(std::span<const std::uint8_t> bytes, Observe& observe) {
    namespace k = kernel;
    using fuzz::require;
    using T = k::Term;
    using P = k::Proposition;
    using E = k::ProofTerm;
    const k::Context context;
    const k::Type bit{k::kBoolean};
    const k::Type z{k::kMathInteger};
    const auto key = k::Type::integer(static_cast<std::uint16_t>(1 + bytes[0] % 64),
                                      (bytes[1] & 1U) ? k::Signedness::Signed : k::Signedness::Unsigned);
    const auto record = k::Type::value("Cell", {z, bit});
    const auto cells = k::Type::indexed(record, 1 + bytes[2]);
    const auto field = static_cast<std::uint32_t>((bytes[1] >> 1U) % 2);
    const auto carrier = field == 0 ? z : bit;
    const auto var = [](std::uint32_t n) {
        return T::variable(k::VarIndex{n});
    };
    const auto at = [&](T subject, T index) {
        return T::project(record, field, T::element(cells, std::move(subject), std::move(index)));
    };
    const auto refl = E::reflexivity();
    const auto witness = at(var(1), var(0));
    const std::array parameters{cells, key, bit, carrier};
    const std::array indices{var(1), var(0), var(2)};
    const std::array actuals{indices[0], indices[1], indices[2], witness};
    const std::array locals{bit, cells, key};
    auto body = P::equality(carrier, at(var(3), var(2)), var(0));
    auto expected = P::equality(carrier, witness, witness);
    auto proof = refl;
    const bool uses_flag = (bytes[2] & 1U) != 0;
    if (uses_flag) {
        body = P::conjunction(std::move(body), P::equality(bit, var(1), var(1)));
        expected = P::conjunction(std::move(expected), P::equality(bit, var(2), var(2)));
        proof = E::conjunction_introduction(std::move(proof), refl);
    }
    for (unsigned i = 0; i < bytes[0] % 4; ++i) {
        body = P::for_all(bit, k::shift(body, 1));
        expected = P::for_all(bit, k::shift(expected, 1));
        proof = E::forall_introduction(bit, std::move(proof));
    }
    const auto staged = k::apply_family(context, locals, parameters, body, indices);
    require(staged && staged->carrier == carrier && k::instantiate(staged->membership, witness) == expected,
            "heterogeneous family preserves projection, key and outer binders");
    const auto open = k::lowering::open_membership(context, parameters, body, actuals);
    require(open.has_value(), "defer checks until closure");
    for (std::size_t i = 0; i < (uses_flag ? 2U : 3U); ++i) {
        expected = P::conjunction(std::move(expected), P::equality(parameters[i], indices[i], indices[i]));
        proof = E::conjunction_introduction(std::move(proof), refl);
    }
    require(open->member == expected, "unconstrained open indices retain exact type checks");
    const auto other = k::Type::indexed(k::Type::value("OtherCell", {z, bit}), 1 + bytes[2]);
    for (unsigned defect = 0; defect < 4; ++defect) {
        const std::array enclosing{defect == 1 ? z : bit, defect == 2 ? other : cells, defect == 3 ? z : key};
        const auto direct = k::expand_membership(context, enclosing, parameters, body, actuals);
        auto goal = open->member;
        auto evidence = proof;
        for (const auto& type : std::views::reverse(enclosing)) {
            goal = P::for_all(type, std::move(goal));
            evidence = E::forall_introduction(type, std::move(evidence));
        }
        const auto checked = k::check(context, goal, evidence, {});
        require(checked.has_value() == direct.has_value() && checked.has_value() == (defect == 0),
                "deferred and direct typing agree on erased, nominal and integer indices");
        observe(context.definitions(), goal, evidence,
                checked ? DefinitionVerdict::Proven : DefinitionVerdict::Rejected);
    }
}

// Decode one bounded grammar for persistent fuzzing and extracted
// replay. The recurrence oracle uses ordinary integers, independently of
// substitution and normalization. No generated step duplicates a subtree.
template <class Observe> void exercise_definition(std::span<const std::uint8_t> bytes, Observe observe) {
    namespace k = kernel;
    using fuzz::require;
    using T = k::Term;
    using P = k::Proposition;
    using E = k::ProofTerm;
    if (bytes.size() < 4)
        return;
    if ((bytes[3] & 32U) != 0)
        exercise_collection(bytes, observe);
    const auto rank = static_cast<unsigned>(bytes[0] % ((bytes[3] & 128U) ? 129U : 17U));
    const auto seed = static_cast<int>(bytes[1]) - 128;
    const auto delta = static_cast<int>(bytes[2]) - 128;
    const auto mode = bytes[3] % 8;
    const k::Type z{k::kMathInteger};
    const k::Type bit{k::kBoolean};
    const auto number = [](int n) {
        return T::literal(k::kMathInteger, n);
    };
    const auto var = [](std::uint32_t slot) {
        return T::variable(k::VarIndex{slot});
    };
    const auto op = [](const T& a, const T& b, bool minus) {
        return T::primitive(minus ? k::PrimOp::SubWrap : k::PrimOp::AddWrap, k::kMathInteger, {a, b});
    };
    const auto controls = bytes.subspan(4, std::min<std::size_t>(bytes.size() - 4, 12));
    auto step = op(var(0), op(var(1), number(delta), false), false);
    for (const auto c : controls) {
        const auto operand = (c & 2U) ? var(2) : (c & 4U) ? var(1) : number(c);
        step = op(step, operand, (c & 1U) != 0);
    }
    k::RecursiveDefinition definition{{z}, z, var(0), step};
    k::Context context;
    if (mode == 0)
        definition.step = var(3);
    if (mode == 1)
        definition.base = T::call(k::DefId{1}, {var(0)});
    const auto result = k::define_recursive(context, k::DefId{0}, definition, rank);
    if (mode < 2) {
        require(!result && context.definition_count() == 0, "ill-founded or unbound equation rejected atomically");
        const std::vector<k::Definition> rows{{k::DefId{0}, "step", {z, z, z}, z, definition.step},
                                              {k::DefId{1}, "zero", {z}, z, definition.base}};
        k::Context direct;
        const auto first = direct.define(rows.front());
        require((mode == 0 && !first) || (mode == 1 && first && !direct.define(rows.back())),
                "malformed rows refused by admission");
        observe(rows, P::equality(z, number(0), number(0)), E::reflexivity(), DefinitionVerdict::Refused);
        return;
    }
    require(result.has_value(), "valid recursion admitted");
    int expected = seed;
    for (unsigned i = 0; i < rank; ++i) {
        expected += static_cast<int>(i) + delta;
        for (const auto c : controls) {
            const int operand = (c & 2U) ? seed : (c & 4U) ? static_cast<int>(i) : static_cast<int>(c);
            expected += (c & 1U) ? -operand : operand;
        }
    }
    const auto call = T::call(*result, {number(seed)});
    const auto normal = k::normalize(context, call);
    require(normal && *normal == number(expected), "normalization agrees with ordinary iteration");
    auto body = P::equality(z, mode & 1 ? var(1) : var(0), mode & 1 ? var(0) : var(1));
    auto proof = E::reflexivity();
    for (const auto c : controls) {
        if (c & 8U) {
            body = P::for_all(bit, k::shift(body, 1));
            proof = E::forall_introduction(bit, std::move(proof));
        } else if (c & 16U) {
            body = P::implication(P::equality(z, var(1), var(1)), std::move(body));
            proof = E::implication_introduction(P::equality(z, call, call), std::move(proof));
        } else {
            body = P::conjunction(std::move(body), P::equality(z, var(0), var(0)));
            proof = E::conjunction_introduction(std::move(proof), E::reflexivity());
        }
    }
    const std::array parameters{z, z};
    const auto family = k::apply_family(context, {}, parameters, body, std::array{call});
    require(family.has_value(), "application at a well-typed call");
    for (int offset = 0; offset < 2; ++offset) {
        const auto actual = number(expected + offset);
        const auto goal = k::expand_membership(context, {}, parameters, body, std::array{call, actual});
        require(goal && *goal == k::instantiate(family->membership, actual), "one-shot and staged application agree");
        const auto checked = k::check(context, *goal, proof, {});
        require(checked.has_value() == (offset == 0), "recursive member and adjacent nonmember");
        observe(context.definitions(), *goal, proof, checked ? DefinitionVerdict::Proven : DefinitionVerdict::Rejected);
    }
}
} // namespace cppl::testing
