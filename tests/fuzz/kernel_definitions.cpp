// SPEC: DEP-007 TERMINATION-002 SOUND-001
// The recursive specialization is the index of a family. Compute the
// expected member independently, then try the adjacent nonmember too.
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/derived.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/fuzz.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <span>

extern "C" int LLVMFuzzerTestOneInput(const std::uint8_t* data, std::size_t size) {
    namespace k = cppl::kernel;
    using cppl::testing::fuzz::require;
    using T = k::Term;
    using P = k::Proposition;
    const std::span bytes{data, size};
    if (bytes.size() < 4)
        return 0;
    const auto rank = static_cast<unsigned>(bytes[0] % 17);
    const auto seed = static_cast<int>(bytes[1]) - 128;
    const auto delta = static_cast<int>(bytes[2]) - 128;
    const auto mode = bytes[3] % 8;
    const auto z = k::Type{k::kMathInteger};
    const auto number = [](int n) {
        return T::literal(k::kMathInteger, n);
    };
    const auto self = T::variable(k::VarIndex{0});
    const auto index = T::variable(k::VarIndex{1});
    const auto increment = T::primitive(k::PrimOp::AddWrap, k::kMathInteger, {index, number(delta)});
    const auto step = T::primitive(k::PrimOp::AddWrap, k::kMathInteger, {self, increment});
    k::RecursiveDefinition definition{{z}, z, self, step};
    k::Context context;
    if (mode == 0)
        definition.step = T::variable(k::VarIndex{3});
    if (mode == 1)
        definition.base = T::call(k::DefId{1}, {self});
    const auto result = k::define_recursive(context, k::DefId{0}, definition, rank);
    if (mode < 2) {
        require(!result && context.definition_count() == 0, "ill-founded or unbound equation rejected atomically");
        return 0;
    }
    require(result.has_value(), "valid recursion admitted");
    int expected = seed;
    for (unsigned i = 0; i < rank; ++i)
        expected += static_cast<int>(i) + delta;
    const auto family = k::apply_family(context, {}, std::array{z, z}, P::equality(z, index, self),
                                        std::array{T::call(*result, {number(seed)})});
    require(family.has_value(), "application at a well-typed call");
    for (int offset = 0; offset < 2; ++offset) {
        const auto goal = k::instantiate(family->membership, number(expected + offset));
        const auto checked = k::check(context, goal, k::ProofTerm::reflexivity(), {});
        require(checked.has_value() == (offset == 0), "recursive index agrees with integer iteration");
    }
    return 0;
}
