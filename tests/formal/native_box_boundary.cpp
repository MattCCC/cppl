// Exercise actual public checker and certificate refusal, not a mock checker.
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/linear.hpp"

#include <cassert>
#include <utility>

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
    // The true premise is discharged before any false-premise proof access.
    // The compiled source grammar additionally refuses the former eager
    // construction order, even though a finite verdict test cannot observe
    // every allocation-failure prefix.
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
    const auto true_refusal = k::check(context, selected_goal, conditional, limits);
    assert(!true_refusal && true_refusal.error().kind == k::RejectionKind::ProofShapeMismatch);
    branch.true_case = k::Box{branch_proof(true)};
    const auto false_refusal = k::check(context, selected_goal, conditional, limits);
    assert(!false_refusal && false_refusal.error().kind == k::RejectionKind::MalformedProofTerm);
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
