// Exercise actual public checker and certificate refusal, not a mock checker.
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cassert>
#include <string>
#include <utility>
#include <variant>

namespace k = cppl::kernel;
int main() {
    const k::CoreLimits limits;
    const k::Context context;
    const auto type = k::Type::integer(8, k::Signedness::Unsigned);
    const auto term = k::Term::literal({8, k::Signedness::Unsigned}, 0);
    const auto eq = k::Proposition::equality(type, term, term);
    const auto refl = k::ProofTerm{k::Reflexivity{}};
    assert(k::check(context, eq, refl, limits).has_value());
    auto goal = k::Proposition::for_all(type, eq);
    auto proof = k::ProofTerm{k::ForallIntroduction{type, k::Box{k::ProofTerm{refl}}}};
    assert(k::check(context, goal, proof, limits).has_value());
    auto& goal_node = std::get<k::Forall>(goal.node);
    auto moved_goal = std::move(goal_node.body);
    assert(!k::check(context, goal, proof, limits).has_value());
    goal_node.body = std::move(moved_goal);
    assert(k::check(context, goal, proof, limits).has_value());
    auto& proof_node = std::get<k::ForallIntroduction>(proof.node);
    auto moved_proof = std::move(proof_node.body);
    assert(!k::check(context, goal, proof, limits).has_value());
    proof_node.body = std::move(moved_proof);
    assert(k::check(context, goal, proof, limits).has_value());
    // The arrow path during universal elimination is also checked, not just *.
    auto elimination =
        k::ProofTerm{k::ForallElimination{k::Box{k::Proposition{goal}}, k::Box{k::ProofTerm{proof}}, term}};
    assert(k::check(context, eq, elimination, limits).has_value());
    auto& elim = std::get<k::ForallElimination>(elimination.node);
    auto moved_quantified = std::move(elim.quantified);
    assert(!k::check(context, eq, elimination, limits).has_value());
    elim.quantified = std::move(moved_quantified);
    assert(k::check(context, eq, elimination, limits).has_value());
    // RFC 0069 checks the entire evidence for gaps before checking either
    // premise. The source grammar separately checks goal construction order.
    const auto condition = k::Term::literal(k::kBoolean, 1);
    const auto one = k::Term::literal({8, k::Signedness::Unsigned}, 1);
    const auto two = k::Term::literal({8, k::Signedness::Unsigned}, 2);
    const auto bound = k::Term::variable(k::VarIndex{0});
    const auto motive = k::Proposition::equality(type, bound, bound);
    const auto selected = k::Term::primitive(k::PrimOp::Select, type.integer_type(), {condition, one, two});
    const auto selected_goal = k::Proposition::equality(type, selected, selected);
    const auto branch_proof = [&](bool positive) {
        return k::ProofTerm{
            k::ImplicationIntroduction{k::Box{k::predicate(condition, positive)}, k::Box{k::ProofTerm{refl}}}};
    };
    auto conditional = k::ProofTerm{k::ConditionalElimination{type, condition, one, two, k::Box{k::Proposition{motive}},
                                                              k::Box{branch_proof(true)}, k::Box{branch_proof(false)}}};
    assert(k::check(context, selected_goal, conditional, limits).has_value());
    auto& branch = std::get<k::ConditionalElimination>(conditional.node);
    auto moved_false = std::move(branch.false_case);
    branch.true_case = k::Box{k::ProofTerm{refl}};
    const auto gap_before_shape = k::check(context, selected_goal, conditional, limits);
    assert(!gap_before_shape && gap_before_shape.error().kind == k::RejectionKind::MalformedProofTerm);
    assert(gap_before_shape.error().detail == "proof term holds a valueless variant or an empty Box");
    branch.true_case = k::Box{branch_proof(true)};
    const auto false_refusal = k::check(context, selected_goal, conditional, limits);
    assert(!false_refusal && false_refusal.error().kind == k::RejectionKind::MalformedProofTerm);
    assert(false_refusal.error().detail == gap_before_shape.error().detail);

    // Both branches are now whole but invalid. Checking the false premise
    // first would report an out-of-scope hypothesis instead of a shape error.
    branch.true_case = k::Box{k::ProofTerm{refl}};
    branch.false_case = k::Box{k::ProofTerm{k::Hypothesis{k::HypothesisIndex{0}}}};
    const auto true_refusal = k::check(context, selected_goal, conditional, limits);
    assert(!true_refusal && true_refusal.error().kind == k::RejectionKind::ProofShapeMismatch);
    branch.true_case = k::Box{branch_proof(true)};
    const auto hypothesis_refusal = k::check(context, selected_goal, conditional, limits);
    assert(!hypothesis_refusal && hypothesis_refusal.error().kind == k::RejectionKind::MalformedProofTerm);
    assert(hypothesis_refusal.error().detail == "evidence names hypothesis 0, and 0 premises are in scope");

    branch.false_case = std::move(moved_false);
    const auto accepted_conditional = k::check(context, selected_goal, conditional, limits);
    assert(accepted_conditional && accepted_conditional->proposition() == selected_goal);
    // A valid first branch must never allow an empty second branch to pass.
    k::ArithmeticSystem sys;
    sys.constraints = {{{}, 0}};
    sys.disjunctions = {{{k::LinearConstraint{{}, 1}, k::LinearConstraint{{}, 2}}}};
    const k::ArithmeticCertificate leaf{k::FarkasSum{{{1, 1}}}};
    auto cert = k::ArithmeticCertificate{
        k::DisjunctionCases{0, k::Box{k::ArithmeticCertificate{leaf}}, k::Box{k::ArithmeticCertificate{leaf}}}};
    assert(k::refutes(sys, cert, limits).has_value());
    auto& cases = std::get<k::DisjunctionCases>(cert.node);
    auto moved_second = std::move(cases.second);
    assert(!k::refutes(sys, cert, limits).has_value());
    cases.second = std::move(moved_second);
    auto moved_first = std::move(cases.first);
    assert(!k::refutes(sys, cert, limits).has_value());
    cases.first = std::move(moved_first);
    assert(k::refutes(sys, cert, limits).has_value());
}
