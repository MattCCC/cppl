#include "cppl/automation/evidence.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/testing/test.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"

#include <cstddef>
#include <cstdint>
#include <utility>
#include <variant>
#include <vector>

namespace {
namespace v = cppl::vir;
namespace k = cppl::kernel;
const auto integer = v::Type::integer(32, false);

// A law declared with one parameter states its proposition under one binder, so
// scope position 0 is that parameter and every further position is a binder the
// proposition introduces itself.
v::Expr value(std::uint32_t position) {
    v::Expr result;
    result.type = integer;
    result.node = v::ParameterRef{position, "x"};
    return result;
}

v::Expr equality(v::Expr left, v::Expr right) {
    v::Expr result;
    result.type = v::Type::proposition();
    result.node = v::FormalEquality{integer, {std::move(left), std::move(right)}};
    return result;
}

v::Expr universal(std::vector<v::Type> binders, v::Expr body) {
    v::Expr result;
    result.type = v::Type::proposition();
    result.node = v::Universal{std::move(binders), {std::move(body)}};
    return result;
}

v::Expr implication(v::Expr premise, v::Expr conclusion) {
    v::Expr result;
    result.type = v::Type::proposition();
    result.node = v::Implication{{std::move(premise), std::move(conclusion)}};
    return result;
}

v::Expr predicate(v::Expr left, v::Expr right) {
    v::Expr result;
    result.type = v::Type::boolean();
    result.node = v::Binary{v::BinaryOp::Equal, {std::move(left), std::move(right)}};
    return result;
}

v::Expr conjunction(v::Expr left, v::Expr right) {
    v::Expr result;
    result.type = v::Type::boolean();
    result.node = v::Binary{v::BinaryOp::And, {std::move(left), std::move(right)}};
    return result;
}

v::Expr disjunction(v::Expr left, v::Expr right) {
    v::Expr result;
    result.type = v::Type::boolean();
    result.node = v::Binary{v::BinaryOp::Or, {std::move(left), std::move(right)}};
    return result;
}

cppl::obligations::Program generate(v::Expr proposition, cppl::diagnostics::Engine& engine) {
    cppl::elaboration::Result elaborated;
    v::Law law;
    law.name = "quantified";
    law.parameters = {{"x", integer}};
    law.proposition = std::move(proposition);
    elaborated.module.laws.push_back(std::move(law));
    return cppl::obligations::generate(elaborated.module, elaborated, engine);
}
} // namespace

// SPEC: SPECEXPR-006, FORALL-001. A fresh logical result between the
// source parameters and a universal binder cannot capture that binder.
CPPL_TEST(characterized_results_do_not_capture_clause_quantifiers) {
    for (bool valid : {false, true}) {
        cppl::elaboration::Result input;
        v::Function callee;
        callee.id = v::FunctionId{0};
        callee.symbol = v::SymbolId{"count"};
        callee.qualified_name = "count";
        callee.parameters = {{"x", integer}};
        callee.result = integer;
        callee.returned_value = value(0);
        callee.contract = v::Contract{.postcondition = predicate(value(1), value(0))};
        input.rejected_functions.push_back({callee.symbol, callee.qualified_name, "verified paths", {}, true});
        auto caller = callee;
        caller.id = v::FunctionId{1};
        caller.symbol = v::SymbolId{"outer"};
        caller.qualified_name = "outer";
        auto call = value(0);
        call.id = v::ExprId{1};
        call.node = v::Call{callee.symbol, callee.qualified_name, {value(0)}};
        auto& claim = caller.contract->postcondition;
        claim.type = v::Type::proposition();
        claim.node =
            v::Connective{v::Connective::Kind::Conjunction,
                          {equality(value(1), call), universal({integer}, equality(value(2), value(valid ? 2 : 0)))}};
        input.module.functions = {std::move(callee), std::move(caller)};
        cppl::diagnostics::Engine engine;
        const auto program = cppl::obligations::generate(input.module, input, engine);
        CPPL_CHECK(!engine.has_errors());
        CPPL_CHECK_EQ(program.contracts.size(), std::size_t{2});
        const auto checked = cppl::automation::verify(program, engine);
        CPPL_CHECK(!checked.empty());
        CPPL_CHECK_EQ(checked.back().verdict.is_proven(), valid);
    }
}

CPPL_TEST(a_universal_lowers_to_a_kernel_quantifier_per_binder) {
    cppl::diagnostics::Engine engine;
    const auto program = generate(universal({integer, integer}, equality(value(1), value(1))), engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(program.obligations.size(), std::size_t{1});

    // One quantifier for the law's parameter and one for each binder.
    const auto& outer = std::get<k::Forall>(program.obligations[0].goal.node);
    const auto& first = std::get<k::Forall>(outer.body->node);
    const auto& second = std::get<k::Forall>(first.body->node);
    CPPL_CHECK(std::holds_alternative<k::Eq>(second.body->node));

    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(checked[0].verdict.is_proven());
}

CPPL_TEST(an_implication_lowers_to_a_kernel_implication) {
    cppl::diagnostics::Engine engine;
    const auto goal = implication(equality(value(0), value(0)), equality(value(0), value(0)));
    const auto program = generate(goal, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(program.obligations.size(), std::size_t{1});
    const auto& quantified = std::get<k::Forall>(program.obligations[0].goal.node);
    CPPL_CHECK(std::holds_alternative<k::Implies>(quantified.body->node));

    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(checked[0].verdict.is_proven());
}

CPPL_TEST(a_binder_is_distinct_from_the_parameter_it_shadows) {
    cppl::diagnostics::Engine engine;
    // `forall y. x == y` under the law's own parameter. The two references must
    // reach different quantifiers, so the proposition is not an instance of
    // reflexivity and nothing proves it.
    const auto program = generate(universal({integer}, equality(value(0), value(1))), engine);
    CPPL_CHECK(!engine.has_errors());

    const auto& outer = std::get<k::Forall>(program.obligations[0].goal.node);
    const auto& inner = std::get<k::Forall>(outer.body->node);
    const auto& body = std::get<k::Eq>(inner.body->node);
    CPPL_CHECK(!(body.lhs == body.rhs));

    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(engine.has_errors());
    CPPL_CHECK(!checked[0].verdict.is_proven());
}

CPPL_TEST(malformed_quantified_propositions_never_become_obligations) {
    for (unsigned attack = 0; attack < 7; ++attack) {
        auto expression = universal({integer}, equality(value(1), value(1)));
        auto& quantified = std::get<v::Universal>(expression.node);
        if (attack == 0)
            quantified.binders.clear();
        if (attack == 1)
            quantified.body.clear();
        if (attack == 2)
            quantified.body.push_back(equality(value(1), value(1)));
        if (attack == 3)
            expression.type = v::Type::boolean();
        if (attack == 4)
            quantified.body[0] = value(1); // an integer, not a proposition
        if (attack == 5)
            quantified.binders[0] = v::Type::proposition();
        if (attack == 6)
            quantified.body[0] = universal({}, equality(value(1), value(1)));

        cppl::diagnostics::Engine engine;
        const auto program = generate(expression, engine);
        CPPL_CHECK(engine.has_errors());
        CPPL_CHECK(program.obligations.empty());
    }
}

CPPL_TEST(malformed_implications_never_become_obligations) {
    for (unsigned attack = 0; attack < 4; ++attack) {
        auto expression = implication(equality(value(0), value(0)), equality(value(0), value(0)));
        auto& operands = std::get<v::Implication>(expression.node).operands;
        if (attack == 0)
            operands.pop_back();
        if (attack == 1)
            operands.push_back(equality(value(0), value(0)));
        if (attack == 2)
            expression.type = v::Type::boolean();
        if (attack == 3)
            operands[1] = value(0); // an integer, not a proposition

        cppl::diagnostics::Engine engine;
        const auto program = generate(expression, engine);
        CPPL_CHECK(engine.has_errors());
        CPPL_CHECK(program.obligations.empty());
    }
}

CPPL_TEST(a_quantified_body_cannot_reach_past_its_own_scope) {
    cppl::diagnostics::Engine engine;
    // One parameter and one binder leave two positions in scope; the third is
    // nothing the proposition may name.
    const auto program = generate(universal({integer}, equality(value(2), value(2))), engine);
    CPPL_CHECK(engine.has_errors());
    CPPL_CHECK(program.obligations.empty());
}

// SPEC: EQ-007 PROOF-011 FORALL-001. A standing equality transports both
// occurrences of x, while the two inner variables remain independently bound.
CPPL_TEST(rewriting_a_quantified_goal_preserves_the_whole_conclusion) {
    const auto family = [](std::uint32_t parameter) {
        return universal({integer, integer},
                         implication(equality(value(2), value(parameter)), equality(value(3), value(parameter))));
    };
    const auto same = equality(value(0), value(1));
    const auto premise = family(1);
    v::Proof proof;
    proof.name = "transport";
    proof.parameters = {{"x", integer}, {"y", integer}};
    proof.proposition = implication(same, implication(premise, family(0)));
    proof.steps = {{v::AssumeStep{"same", same}, {}},
                   {v::AssumeStep{"all", premise}, {}},
                   {v::RewriteStep{{v::HypothesisRef{0}, "same"}, {}}, {}},
                   {v::ExactStep{{v::HypothesisRef{1}, "all"}, {}}, {}}};
    cppl::diagnostics::Engine engine;
    cppl::elaboration::Result elaborated;
    elaborated.module.proofs.push_back(std::move(proof));
    const auto program = cppl::obligations::generate(elaborated.module, elaborated, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(program.proofs.size(), std::size_t{1});
    const auto& written = program.proofs.front();
    CPPL_CHECK(written.assumptions.empty());
    CPPL_CHECK(k::check(program.context, written.goal, written.term, {}).has_value());
    const auto& x = std::get<k::ForallIntroduction>(written.term.node);
    const auto& y = std::get<k::ForallIntroduction>(x.body->node);
    const auto& first = std::get<k::ImplicationIntroduction>(y.body->node);
    const auto& second = std::get<k::ImplicationIntroduction>(first.body->node);
    auto rewrite = std::get<k::EqualityElimination>(second.body->node);
    CPPL_CHECK(std::holds_alternative<k::Forall>(rewrite.motive->node));
    std::swap(rewrite.lhs, rewrite.rhs);
    auto body = k::ProofTerm::implication_introduction(*second.premise, k::ProofTerm{std::move(rewrite)});
    body = k::ProofTerm::implication_introduction(*first.premise, std::move(body));
    auto corrupted =
        k::ProofTerm::forall_introduction(x.binder, k::ProofTerm::forall_introduction(y.binder, std::move(body)));
    CPPL_CHECK(!k::check(program.context, written.goal, corrupted, {}));
}

CPPL_TEST(a_false_universal_is_rejected_by_the_kernel) {
    cppl::diagnostics::Engine engine;
    v::Expr zero;
    zero.type = integer;
    zero.node = v::IntLiteral{0};
    const auto program = generate(universal({integer}, equality(value(1), zero)), engine);
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(engine.has_errors());
    CPPL_CHECK(!checked[0].verdict.is_proven());
}

CPPL_TEST(a_false_implication_is_rejected_by_the_kernel) {
    cppl::diagnostics::Engine engine;
    v::Expr zero;
    zero.type = integer;
    zero.node = v::IntLiteral{0};
    v::Expr one;
    one.type = integer;
    one.node = v::IntLiteral{1};
    const auto program = generate(implication(equality(value(0), zero), equality(value(0), one)), engine);
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(engine.has_errors());
    CPPL_CHECK(!checked[0].verdict.is_proven());
}

CPPL_TEST(equivalence_is_two_opposite_kernel_implications) {
    cppl::diagnostics::Engine engine;
    v::Expr goal;
    goal.type = v::Type::proposition();
    const auto side = equality(value(0), value(0));
    goal.node = v::Connective{v::Connective::Kind::Equivalence, {side, side}};
    const auto program = generate(goal, engine);
    CPPL_CHECK(!engine.has_errors());
    const auto& quantified = std::get<k::Forall>(program.obligations.at(0).goal.node);
    const auto& pair = std::get<k::And>(quantified.body->node);
    const auto& forward = std::get<k::Implies>(pair.left->node);
    const auto& backward = std::get<k::Implies>(pair.right->node);
    CPPL_CHECK(*forward.premise == *backward.conclusion);
    CPPL_CHECK(*forward.conclusion == *backward.premise);
    const auto verified = cppl::automation::verify(program, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(verified.at(0).verdict.is_proven());
}

CPPL_TEST(malformed_formal_connectives_are_refused) {
    for (const auto kind :
         {v::Connective::Kind::Conjunction, v::Connective::Kind::Disjunction, v::Connective::Kind::Equivalence}) {
        for (unsigned attack = 0; attack < 5; ++attack) {
            v::Expr goal;
            goal.type = v::Type::proposition();
            goal.node = v::Connective{kind, {equality(value(0), value(0)), equality(value(0), value(0))}};
            auto& operands = std::get<v::Connective>(goal.node).operands;
            if (attack == 0)
                operands.clear();
            if (attack == 1)
                operands.pop_back();
            if (attack == 2)
                operands.push_back(operands[0]);
            if (attack == 3)
                goal.type = v::Type::boolean();
            if (attack == 4)
                operands[1] = value(0);
            cppl::diagnostics::Engine engine;
            const auto program = generate(goal, engine);
            CPPL_CHECK(engine.has_errors());
            CPPL_CHECK(program.obligations.empty());
        }
    }
}

CPPL_TEST(a_conjunction_lowers_to_two_kernel_checked_propositions) {
    cppl::diagnostics::Engine engine;
    const auto same = predicate(value(0), value(0));
    const auto program = generate(conjunction(same, conjunction(same, same)), engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(program.obligations.size(), std::size_t{1});
    const auto& outer = std::get<k::Forall>(program.obligations[0].goal.node);
    CPPL_CHECK(std::holds_alternative<k::And>(outer.body->node));
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(checked[0].verdict.is_proven());
}

CPPL_TEST(malformed_conjunctions_never_become_obligations) {
    for (unsigned attack = 0; attack < 7; ++attack) {
        const auto same = predicate(value(0), value(0));
        auto expression = conjunction(same, same);
        auto& operands = std::get<v::Binary>(expression.node).operands;
        if (attack == 0)
            operands.pop_back();
        if (attack == 1)
            operands.push_back(same);
        if (attack == 2)
            expression.type = integer;
        if (attack == 3)
            operands[0] = value(0);
        if (attack == 4)
            operands[1] = value(0);
        if (attack == 5)
            operands[1] = predicate(value(1), value(1));
        if (attack == 6)
            operands[1] = equality(value(0), value(0)); // not a C++ Boolean operand
        cppl::diagnostics::Engine engine;
        const auto program = generate(expression, engine);
        CPPL_CHECK(engine.has_errors());
        CPPL_CHECK(program.obligations.empty());
    }
}

CPPL_TEST(a_disjunction_lowers_to_a_kernel_disjunction) {
    cppl::diagnostics::Engine engine;
    const auto same = predicate(value(0), value(0));
    v::Expr zero;
    zero.type = integer;
    zero.node = v::IntLiteral{0};
    const auto other = predicate(value(0), zero);

    // Only the left side holds of every value, so acceptance means the side that
    // holds was the one introduced.
    const auto program = generate(disjunction(same, other), engine);
    CPPL_CHECK(!engine.has_errors());
    const auto& outer = std::get<k::Forall>(program.obligations.at(0).goal.node);
    CPPL_CHECK(std::holds_alternative<k::Or>(outer.body->node));
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(checked[0].verdict.is_proven());

    // And the mirrored goal, whose holding side is the right one.
    cppl::diagnostics::Engine mirrored;
    const auto swapped = generate(disjunction(other, same), mirrored);
    CPPL_CHECK(cppl::automation::verify(swapped, mirrored)[0].verdict.is_proven());
    CPPL_CHECK(!mirrored.has_errors());
}

CPPL_TEST(a_disjunction_of_two_unestablished_sides_is_not_proven) {
    cppl::diagnostics::Engine engine;
    v::Expr zero;
    zero.type = integer;
    zero.node = v::IntLiteral{0};
    v::Expr one;
    one.type = integer;
    one.node = v::IntLiteral{1};

    // x = 0 || x = 1 holds at some values and not at others, so neither side can
    // be introduced for the quantified goal.
    const auto program = generate(disjunction(predicate(value(0), zero), predicate(value(0), one)), engine);
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!checked[0].verdict.is_proven());
    CPPL_CHECK(engine.has_errors());
}

CPPL_TEST(a_disjunctive_premise_is_used_by_cases) {
    cppl::diagnostics::Engine engine;
    v::Expr zero;
    zero.type = integer;
    zero.node = v::IntLiteral{0};

    // (x = 0 || x = 0) -> x = 0 holds by the same conclusion in both cases, and
    // the evidence for it is a case analysis the kernel checks.
    const auto side = predicate(value(0), zero);
    const auto program = generate(implication(disjunction(side, side), equality(value(0), zero)), engine);
    CPPL_CHECK(!engine.has_errors());
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(checked[0].verdict.is_proven());
}

CPPL_TEST(malformed_disjunctions_never_become_obligations) {
    for (unsigned attack = 0; attack < 5; ++attack) {
        const auto same = predicate(value(0), value(0));
        auto expression = disjunction(same, same);
        auto& operands = std::get<v::Binary>(expression.node).operands;
        if (attack == 0)
            operands.pop_back();
        if (attack == 1)
            operands.push_back(same);
        if (attack == 2)
            expression.type = integer;
        if (attack == 3)
            operands[1] = value(0);
        if (attack == 4)
            operands[1] = equality(value(0), value(0)); // not a C++ Boolean operand
        cppl::diagnostics::Engine engine;
        const auto program = generate(expression, engine);
        CPPL_CHECK(engine.has_errors());
        CPPL_CHECK(program.obligations.empty());
    }
}

CPPL_TEST(a_disjunction_is_a_different_obligation_than_a_conjunction) {
    cppl::diagnostics::Engine engine;
    const auto same = predicate(value(0), value(0));
    v::Expr zero;
    zero.type = integer;
    zero.node = v::IntLiteral{0};
    const auto other = predicate(value(0), zero);
    const auto first = generate(disjunction(same, other), engine).obligations.at(0).id;
    CPPL_CHECK(first == generate(disjunction(same, other), engine).obligations.at(0).id);
    CPPL_CHECK(!(first == generate(disjunction(other, same), engine).obligations.at(0).id));
    CPPL_CHECK(!(first == generate(conjunction(same, other), engine).obligations.at(0).id));
    CPPL_CHECK(!(first == generate(implication(same, other), engine).obligations.at(0).id));
}

CPPL_TEST(conjunction_identity_tracks_both_sides_and_their_order) {
    cppl::diagnostics::Engine engine;
    const auto same = predicate(value(0), value(0));
    v::Expr zero;
    zero.type = integer;
    zero.node = v::IntLiteral{0};
    const auto other = predicate(value(0), zero);
    const auto first = generate(conjunction(same, other), engine).obligations.at(0).id;
    CPPL_CHECK(first == generate(conjunction(same, other), engine).obligations.at(0).id);
    CPPL_CHECK(!(first == generate(conjunction(same, same), engine).obligations.at(0).id));
    CPPL_CHECK(!(first == generate(conjunction(other, other), engine).obligations.at(0).id));
    CPPL_CHECK(!(first == generate(conjunction(other, same), engine).obligations.at(0).id));
    CPPL_CHECK(!(first == generate(implication(same, other), engine).obligations.at(0).id));
    CPPL_CHECK(!engine.has_errors());
}

CPPL_TEST(conjunction_identity_tracks_definitions_reached_from_either_side) {
    const auto identity = [](bool right, std::int64_t returned) {
        cppl::elaboration::Result elaborated;
        v::Function function;
        function.id = v::FunctionId{0};
        function.symbol = v::SymbolId{"constant"};
        function.qualified_name = "constant";
        function.result = integer;
        function.purity = v::Purity::Pure;
        v::Expr body;
        body.type = integer;
        body.node = v::IntLiteral{returned};
        function.returned_value = body;
        elaborated.module.functions.push_back(function);
        v::Expr call;
        call.type = integer;
        call.node = v::Call{function.symbol, function.qualified_name, {}};
        const auto dependent = predicate(call, call);
        const auto same = predicate(value(0), value(0));
        v::Law law;
        law.name = "dependency";
        law.parameters = {{"x", integer}};
        law.proposition = right ? conjunction(same, dependent) : conjunction(dependent, same);
        elaborated.module.laws.push_back(law);
        cppl::diagnostics::Engine engine;
        const auto program = cppl::obligations::generate(elaborated.module, elaborated, engine);
        CPPL_CHECK(!engine.has_errors());
        CPPL_CHECK_EQ(program.obligations.size(), std::size_t{1});
        return program.obligations.at(0).id;
    };
    for (const bool right : {false, true}) {
        CPPL_CHECK(identity(right, 0) == identity(right, 0));
        CPPL_CHECK(!(identity(right, 0) == identity(right, 1)));
    }
}

namespace {
// `type Small = unsigned where (self < 10u);`, and `position < 10u`.
v::Expr below_ten(std::uint32_t position) {
    v::Expr ten;
    ten.type = integer;
    ten.node = v::IntLiteral{10};
    v::Expr result;
    result.type = v::Type::boolean();
    result.node = v::Binary{v::BinaryOp::Less, {value(position), std::move(ten)}};
    return result;
}

v::Type small() {
    v::Type refined = integer;
    refined.refinements.push_back(v::Refinement{"Small", {}, {}});
    return refined;
}

// A law over `parameter` stating `proposition`, in a unit that declares Small
// unless `declared` is false.
cppl::obligations::Program refined(v::Type parameter, v::Expr proposition, cppl::diagnostics::Engine& engine,
                                   bool declared = true) {
    cppl::elaboration::Result elaborated;
    if (declared) {
        v::RefinementDeclaration declaration;
        declaration.name = "Small";
        declaration.base = integer;
        declaration.predicate = below_ten(0);
        elaborated.module.refinements.push_back(std::move(declaration));
    }
    v::Law law;
    law.name = "ranged";
    law.parameters = {{"x", std::move(parameter)}};
    law.proposition = std::move(proposition);
    elaborated.module.laws.push_back(std::move(law));
    return cppl::obligations::generate(elaborated.module, elaborated, engine);
}
} // namespace

// SPEC: FORALL-001
// `forall (Small y) { y < 10u }` ranges over the values of Small: it is the
// kernel's `forall u32. y < 10 -> y < 10`, and so it holds. Over every unsigned
// it would be false.
CPPL_TEST(a_refined_binder_ranges_over_the_values_of_its_refinement) {
    cppl::diagnostics::Engine engine;
    const auto program = refined(integer, universal({small()}, below_ten(1)), engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(program.obligations.size(), std::size_t{1});
    const auto& parameter = std::get<k::Forall>(program.obligations.at(0).goal.node);
    const auto& binder = std::get<k::Forall>(parameter.body->node);
    const auto& membership = std::get<k::Implies>(binder.body->node);
    CPPL_CHECK(*membership.premise == *membership.conclusion);
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(checked.at(0).verdict.is_proven());
}

// A law's own refined parameter is quantified exactly as a binder is.
CPPL_TEST(a_refined_parameter_ranges_over_the_values_of_its_refinement) {
    cppl::diagnostics::Engine engine;
    const auto program = refined(small(), below_ten(0), engine);
    CPPL_CHECK(!engine.has_errors());
    const auto& parameter = std::get<k::Forall>(program.obligations.at(0).goal.node);
    const auto& membership = std::get<k::Implies>(parameter.body->node);
    CPPL_CHECK(*membership.premise == *membership.conclusion);
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(checked.at(0).verdict.is_proven());
}

// Unrefined binders state no premise, so their propositions are unchanged.
CPPL_TEST(an_unrefined_binder_states_no_membership) {
    cppl::diagnostics::Engine engine;
    const auto program = refined(integer, universal({integer}, below_ten(1)), engine);
    const auto& parameter = std::get<k::Forall>(program.obligations.at(0).goal.node);
    const auto& binder = std::get<k::Forall>(parameter.body->node);
    CPPL_CHECK(std::holds_alternative<k::Eq>(binder.body->node));
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!checked.at(0).verdict.is_proven());
}

// A refinement the unit states no predicate for gives a binder no range, so
// the proposition is refused rather than quantified over the base type.
CPPL_TEST(a_binder_of_an_unstated_refinement_is_refused) {
    for (const bool binder : {true, false}) {
        cppl::diagnostics::Engine engine;
        const auto program = binder ? refined(integer, universal({small()}, below_ten(1)), engine, false)
                                    : refined(small(), below_ten(0), engine, false);
        CPPL_CHECK(engine.has_errors());
        CPPL_CHECK(program.obligations.empty());
    }
}

// `Eq<Small>(a, b)` equates values of Small, so the proposition states that
// both operands are such values beside their equality, and fails where one is
// not shown to be.
CPPL_TEST(a_formal_equality_at_a_refinement_type_states_membership) {
    cppl::diagnostics::Engine engine;
    v::Expr goal;
    goal.type = v::Type::proposition();
    goal.node = v::FormalEquality{small(), {value(0), value(0)}};
    const auto program = refined(integer, std::move(goal), engine);
    CPPL_CHECK(!engine.has_errors());
    const auto& parameter = std::get<k::Forall>(program.obligations.at(0).goal.node);
    CPPL_CHECK(std::holds_alternative<k::And>(parameter.body->node));
    const auto checked = cppl::automation::verify(program, engine);
    CPPL_CHECK(!checked.at(0).verdict.is_proven());
}
