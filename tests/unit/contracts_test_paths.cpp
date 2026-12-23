// The return paths of a body that branches, and the contract composed from
// their proofs (SPEC.md 12.7).

#include "contracts_test_support.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/expr.hpp"

#include <algorithm>
#include <cstddef>
#include <utility>
#include <variant>
#include <vector>

using namespace contracts_test_detail;

namespace {

namespace o = cppl::obligations;

// `x == y ? y : x`, which is `x` either way.
v::Expr chosen() {
    v::Expr expression;
    expression.type = vUnsigned;
    expression.node = v::Conditional{{equality(parameter(0), parameter(1)), parameter(1), parameter(0)}};
    return expression;
}

// `return <returned>;` against `result == x`.
o::Program returning(v::Expr returned) {
    auto function = first();
    function.returned_value = std::move(returned);
    cppl::elaboration::Result elaborated;
    elaborated.module.functions.push_back(std::move(function));
    cppl::diagnostics::Engine engine;
    auto program = o::generate(elaborated.module, elaborated, engine);
    CPPL_CHECK(!engine.has_errors());
    return program;
}

o::Program branching() {
    auto program = returning(chosen());
    CPPL_CHECK_EQ(program.obligations.size(), std::size_t{3});
    CPPL_CHECK_EQ(program.contracts.front().paths.size(), std::size_t{2});
    return program;
}

// `unsigned l0 = <chosen>; return <returned>;` against `result == x`.
o::Program deciding(v::Expr returned) {
    return returning(versioned(0, chosen(), std::move(returned)));
}

// Whether every path is proven, and whether the whole contract is.
std::pair<bool, bool> verdicts(const o::Program& program) {
    cppl::diagnostics::Engine engine;
    const auto results = cppl::automation::verify(program, engine);
    CPPL_CHECK(!results.empty());
    CPPL_CHECK(program.obligations.back().origin == o::Origin::FunctionContract);
    CPPL_CHECK_EQ(engine.has_errors(), !results.back().verdict.is_proven());
    return {
        std::all_of(results.begin(), results.end() - 1, [](const auto& result) { return result.verdict.is_proven(); }),
        results.back().verdict.is_proven()};
}

} // namespace

CPPL_TEST(branch_paths_are_independently_proven_before_export) {
    const auto program = branching();
    cppl::diagnostics::Engine engine;
    const auto results = cppl::automation::verify(program, engine);
    for (const auto& result : results)
        CPPL_CHECK(result.verdict.is_proven());
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(program.obligations[0].origin == o::Origin::ReturnPath);
    CPPL_CHECK(program.obligations[1].origin == o::Origin::ReturnPath);
    CPPL_CHECK(program.obligations[2].origin == o::Origin::FunctionContract);
    CPPL_CHECK(!(program.obligations[0].id == program.obligations[1].id));
}

CPPL_TEST(a_missing_path_cannot_export_a_contract) {
    auto program = branching();
    program.contracts.front().paths.pop_back();
    cppl::diagnostics::Engine engine;
    const auto results = cppl::automation::verify(program, engine);
    CPPL_CHECK(!results.back().verdict.is_proven());
}

CPPL_TEST(a_path_cannot_borrow_the_other_arms_premise) {
    auto program = branching();
    auto& paths = program.contracts.front().paths;
    paths[1].reasoning_goal = paths[0].reasoning_goal;
    cppl::diagnostics::Engine engine;
    const auto results = cppl::automation::verify(program, engine);
    CPPL_CHECK(!results[1].verdict.is_proven());
    CPPL_CHECK(!results.back().verdict.is_proven());
}

CPPL_TEST(a_changed_conditional_body_cannot_reuse_assembled_evidence) {
    auto program = branching();
    auto& body = std::get<k::Prim>(program.contracts.front().returned_value.node);
    body.arguments[1] = k::Term::literal(kUnsigned.integer_type(), 0);
    cppl::diagnostics::Engine engine;
    const auto results = cppl::automation::verify(program, engine);
    CPPL_CHECK(!results.back().verdict.is_proven());
}

// SPEC: VERIFIED-019, VERIFIED-027
// The path that takes a local's condition first says where the local is read
// in what the function returns: everywhere, or nowhere.
CPPL_TEST(a_condition_names_the_local_it_decides) {
    for (const bool read : {true, false}) {
        const auto program = deciding(read ? local(0) : parameter(0));
        const auto& paths = program.contracts.front().paths;
        CPPL_CHECK_EQ(paths.size(), std::size_t{2});
        CPPL_CHECK_EQ(paths[0].conditions.size(), std::size_t{1});
        CPPL_CHECK_EQ(paths[1].conditions.size(), std::size_t{1});
        const auto& decided = paths[0].conditions[0].local;
        CPPL_CHECK(decided.has_value());
        CPPL_CHECK(!paths[1].conditions[0].local.has_value());
        // Under the local's binder: the local is 0, then `y` and `x`.
        CPPL_CHECK(decided->returned == k::Term::variable(k::VarIndex{read ? 0U : 2U}));
        const auto* selection = std::get_if<k::Prim>(&decided->selection.node);
        CPPL_CHECK(selection != nullptr);
        CPPL_CHECK(selection->op == k::PrimOp::Select);
        CPPL_CHECK(verdicts(program) == std::pair(true, true));
    }
    // The selection itself, returned as written, decides no local.
    CPPL_CHECK(!branching().contracts.front().paths[0].conditions[0].local.has_value());
}

// SPEC: VERIFIED-019, VERIFIED-027
// Two locals may denote the same selection. Each condition opens its own, on
// the first path beneath it.
CPPL_TEST(equal_conditional_locals_are_opened_one_at_a_time) {
    const auto program = deciding(versioned(1, chosen(), local(0)));
    const auto& paths = program.contracts.front().paths;
    CPPL_CHECK_EQ(paths.size(), std::size_t{4});
    const std::vector<std::pair<bool, bool>> opened{{true, true}, {false, false}, {false, true}, {false, false}};
    for (std::size_t index = 0; index < paths.size(); ++index) {
        CPPL_CHECK_EQ(paths[index].conditions.size(), std::size_t{2});
        CPPL_CHECK_EQ(paths[index].conditions[0].local.has_value(), opened[index].first);
        CPPL_CHECK_EQ(paths[index].conditions[1].local.has_value(), opened[index].second);
    }
    CPPL_CHECK(verdicts(program) == std::pair(true, true));
}

// SPEC: VERIFIED-019, VERIFIED-027
// What a condition says of its local only proposes evidence. Withheld or
// forged, it leaves the paths proven and exports no contract.
CPPL_TEST(a_forged_local_cannot_export_a_contract) {
    const auto forged = [](v::Expr returned, const auto& forge) {
        auto program = deciding(std::move(returned));
        auto& decided = program.contracts.front().paths[0].conditions[0].local;
        CPPL_CHECK(decided.has_value());
        o::DecidedLocal claimed = *decided;
        forge(claimed);
        decided = std::move(claimed);
        return verdicts(program);
    };
    CPPL_CHECK(forged(local(0), [](o::DecidedLocal&) {}) == std::pair(true, true));

    // `y` for the `x` the function returns.
    CPPL_CHECK(forged(parameter(0), [](o::DecidedLocal& claimed) {
                   claimed.returned = k::Term::variable(k::VarIndex{1});
               }) == std::pair(true, false));

    // The arms of the selection the local denotes, exchanged.
    CPPL_CHECK(forged(local(0), [](o::DecidedLocal& claimed) {
                   auto& selection = std::get<k::Prim>(claimed.selection.node);
                   std::swap(selection.arguments[1], selection.arguments[2]);
               }) == std::pair(true, false));

    // A term that selects nothing.
    CPPL_CHECK(forged(local(0), [](o::DecidedLocal& claimed) {
                   claimed.selection = k::Term::variable(k::VarIndex{1});
               }) == std::pair(true, false));

    auto withheld = deciding(parameter(0));
    withheld.contracts.front().paths[0].conditions[0].local.reset();
    CPPL_CHECK(verdicts(withheld) == std::pair(true, false));
}
