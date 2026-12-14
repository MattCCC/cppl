// The terms the resource rules build and the propositions they owe (SPEC.md
// MEM-017, MEM-020; RFC 0031 MSP-048).
//
// A producer and the checker spell each bound with the same functions, so the
// checker can compare bounds by spelling. Only the spelling settles a
// comparison; whatever it does not settle is owed as a proposition, and the
// closure an evidence obligation must state is fixed by the function's
// variables and the context.

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"

#include <cstdint>
#include <variant>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

kernel::Term var(std::uint32_t index) {
    return kernel::Term::variable(kernel::VarIndex{index});
}

// SPEC: MEM-017
CPPL_TEST(LiteralsFoldAndUnitsDrop) {
    CPPL_CHECK(resource::plus(resource::integer(2), resource::integer(3)) == resource::integer(5));
    CPPL_CHECK(resource::times(resource::integer(4), resource::integer(3)) == resource::integer(12));
    CPPL_CHECK(resource::plus(var(0), resource::integer(0)) == var(0));
    CPPL_CHECK(resource::plus(resource::integer(0), var(0)) == var(0));
    CPPL_CHECK(resource::times(var(1), resource::integer(1)) == var(1));
    // Anything else is spelled out, so `x + 1` is not `1 + x`.
    CPPL_CHECK(!(resource::plus(var(0), resource::integer(1)) == resource::plus(resource::integer(1), var(0))));
    CPPL_CHECK(std::holds_alternative<kernel::Prim>(resource::plus(var(0), var(1)).node));
}

// SPEC: MEM-017
CPPL_TEST(FoldingStopsAtItsBound) {
    const kernel::Term big = resource::integer(resource::kFoldBound + 1);
    CPPL_CHECK(std::holds_alternative<kernel::Prim>(resource::plus(big, resource::integer(1)).node));
    CPPL_CHECK(std::holds_alternative<kernel::Prim>(resource::times(big, resource::integer(2)).node));
}

// SPEC: MEM-020
CPPL_TEST(OnlyTheSpellingSettlesAComparison) {
    CPPL_CHECK(!resource::owe_at_most(var(0), var(0)).has_value());
    CPPL_CHECK(!resource::owe_at_most(resource::integer(1), resource::integer(2)).has_value());
    CPPL_CHECK(!resource::owe_below(resource::integer(1), resource::integer(2)).has_value());
    CPPL_CHECK(!resource::owe_equal(var(3), var(3)).has_value());
    // Nearest negatives: equal values spelled apart, a literal comparison that
    // fails, and a strict comparison of a term with itself are all owed.
    CPPL_CHECK(
        resource::owe_equal(resource::plus(var(0), resource::integer(1)), resource::plus(resource::integer(1), var(0)))
            .has_value());
    CPPL_CHECK(resource::owe_at_most(resource::integer(3), resource::integer(2)).has_value());
    CPPL_CHECK(resource::owe_below(var(0), var(0)).has_value());
    CPPL_CHECK(resource::owe_below(resource::integer(2), resource::integer(2)).has_value());
    const auto owed = resource::owe_at_most(var(0), var(1));
    CPPL_CHECK(owed.has_value() && *owed == resource::at_most(var(0), var(1)));
}

// SPEC: MEM-020
CPPL_TEST(ClosureQuantifiesEveryVariableAndAssumesTheContext) {
    resource::Function function;
    function.logical = {kernel::Type{kernel::kMathInteger}, kernel::Type{kernel::kBoolean}};
    const std::vector<kernel::Proposition> context = {resource::at_most(resource::integer(0), var(0)),
                                                      resource::below(var(0), var(1))};
    const kernel::Proposition owed = resource::at_most(var(0), var(1));
    const kernel::Proposition expected = kernel::Proposition::for_all(
        kernel::Type{kernel::kBoolean},
        kernel::Proposition::for_all(
            kernel::Type{kernel::kMathInteger},
            kernel::Proposition::implication(context[0], kernel::Proposition::implication(context[1], owed))));
    CPPL_CHECK(resource::closure(function, context, owed) == expected);
    // With no variables and no context, the closure is the proposition.
    CPPL_CHECK(resource::closure(resource::Function{}, {}, owed) == owed);
}

} // namespace
