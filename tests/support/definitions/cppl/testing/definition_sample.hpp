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
#include <span>
#include <utility>
#include <vector>

namespace cppl::testing {
enum class DefinitionVerdict : std::uint8_t { Proven, Rejected, Refused };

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
