// A native/Coq fixed-fuel regression, not a source refinement proof.
#include "cppl/kernel/check.hpp"

#include <cassert>
#include <cstdint>

using namespace cppl::kernel;

int main() {
    const IntType i8{8, Signedness::Signed};
    const Type type{i8};
    const Term zero = Term::literal(i8, 0);
    Context context;
    assert(context.define({DefId{0}, "zero", {}, type, zero}));
    for (std::uint32_t id = 1; id <= 512; ++id) {
        assert(context.define({DefId{id}, "chain", {}, type, Term::call(DefId{id - 1}, {})}));
    }
    assert(context.definition_count() == 513);
    const auto lhs = Term::call(DefId{512}, {});
    const auto goal = Proposition::equality(type, lhs, zero);
    const auto proof = ProofTerm::reflexivity();
    CoreLimits limits;
    assert(limits.max_term_depth == 512);
    assert(!normalize(context, lhs, limits));
    assert(!check(context, goal, proof, limits));
    limits.max_term_depth = 513;
    const auto normalized = normalize(context, lhs, limits);
    assert(normalized && *normalized == zero);
    const auto accepted = check(context, goal, proof, limits);
    assert(accepted && accepted->proposition() == goal);
}
