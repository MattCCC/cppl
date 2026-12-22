#include "cppl/decomposition/decomposition.hpp"
#include "cppl/decomposition/providers.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"

#include <cstddef>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

// The `bool` provider (SPEC.md 20.1, CASE-003).
//
// What C++ states exist
//   A `bool` holds `true` or `false` and nothing else ([basic.fundamental]).
//
// How those states map into proof propositions
//   `true` has the discriminator `subject` itself; `false` is the negation,
//   `!subject`.
//
// Why the partition is exhaustive
//   The two discriminators are each other's negation, so the partition is
//   complete with no residual case. The engine splits on the first and gives
//   the second arm the fact that it is false; the kernel checks that split, so
//   exhaustiveness is a property of the evidence, not a claim made here.
//
// What bindings mean
//   Neither case binds anything: the case fact is all there is to know.
//
// What is deliberately not inferred
//   Nothing about where the value came from. The labels are the reserved words
//   `true` and `false`, matched by spelling; an expression that merely
//   evaluates to one of them is not a label.
namespace cppl::decomposition {
namespace {

class BooleanProvider final : public Provider {
  public:
    [[nodiscard]] std::string_view name() const override {
        return "bool";
    }

    [[nodiscard]] bool recognizes(const vir::Type& type) const override {
        return type.is_boolean() && !type.representation.is_known();
    }

    [[nodiscard]] Decomposition decompose(const Subject& subject) const override {
        SumDecomposition sum;
        sum.exhaustiveness = ExhaustivenessModel::Complete;
        vir::Expr negated;
        negated.type = vir::Type::boolean();
        negated.provenance = subject.expression.provenance;
        negated.node = vir::Negation{{subject.expression}};
        sum.cases.push_back(CaseDescriptor{CaseLabel{"true", false}, subject.expression, {}});
        sum.cases.push_back(CaseDescriptor{CaseLabel{"false", false}, std::move(negated), {}});
        return sum;
    }

    // Both labels are reserved words, matched by spelling, so no resolved
    // expression names a case.
    [[nodiscard]] std::optional<std::size_t> resolve_label(const SumDecomposition& /*decomposition*/,
                                                           const vir::Expr& /*label*/) const override {
        return std::nullopt;
    }
};

} // namespace

const Provider& boolean_provider() {
    static const BooleanProvider provider;
    return provider;
}

} // namespace cppl::decomposition
