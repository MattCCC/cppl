// A variant that an exception left valueless and a Box that was moved from are
// objects a caller can pass. The kernel refuses them by value at its entry
// points; neither std::bad_variant_access nor InvalidBoxAccess escapes
// (RFC 0069).
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/testing/test.hpp"

#include <cstdint>
#include <limits>
#include <span>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace {
namespace k = cppl::kernel;
const auto u32 = k::Type::integer(32, k::Signedness::Unsigned);

const std::string kGoalGap = "proposition holds a valueless variant or an empty Box";
const std::string kProofGap = "proof term holds a valueless variant or an empty Box";

// The conversion fails as a constructor that runs out of storage would.
struct Interrupted {};
template <typename Alternative> struct Throws {
    // Implicit on purpose: variant::emplace constructs the alternative from it.
    // NOLINTNEXTLINE(google-explicit-constructor,hicpp-explicit-conversions)
    operator Alternative() const {
        throw Interrupted{};
    }
};

// Leaves the variant valueless: emplace destroys the alternative held, and the
// construction of the new one throws ([variant.mod]). No alternative here is
// trivially copyable, so no library keeps the old value instead.
template <typename Alternative, typename Variant> void interrupt(Variant& node) {
    bool interrupted = false;
    try {
        node.template emplace<Alternative>(Throws<Alternative>{});
    } catch (const Interrupted&) {
        interrupted = true;
    }
    CPPL_CHECK(interrupted);
}

k::Term zero() {
    return k::Term::literal(u32.integer_type(), 0);
}
k::Term sum(k::Term left, k::Term right) {
    return k::Term::primitive(k::PrimOp::AddWrap, u32.integer_type(), {std::move(left), std::move(right)});
}
k::Proposition identity() {
    return k::Proposition::equality(u32, zero(), zero());
}

k::Type valueless_type() {
    k::Type type = k::Type::value("cppl:test:incomplete");
    interrupt<k::ValueType>(type.node);
    return type;
}
k::Term valueless_term() {
    k::Term term = k::Term::call(k::DefId{0}, {});
    interrupt<k::Call>(term.node);
    return term;
}
k::Proposition valueless_proposition() {
    k::Proposition proposition = identity();
    interrupt<k::Eq>(proposition.node);
    return proposition;
}
k::ProofTerm valueless_proof() {
    k::ProofTerm proof = k::ProofTerm::forall_introduction(u32, k::ProofTerm::reflexivity());
    interrupt<k::ForallIntroduction>(proof.node);
    return proof;
}
k::ArithmeticCertificate valueless_certificate() {
    k::ArithmeticCertificate certificate{k::FarkasSum{}};
    interrupt<k::FarkasSum>(certificate.node);
    return certificate;
}

// A Box that was moved from is live and empty.
template <typename T> void take(k::Box<T>& box) {
    const k::Box<T> taken{std::move(box)};
    static_cast<void>(taken);
}
// The object with one Box of the alternative it holds emptied. It is moved
// throughout, since copying an empty Box throws at the caller.
template <typename Object, typename Alternative, typename Held>
Object emptied(Object object, k::Box<Held> Alternative::* box) {
    take(std::get<Alternative>(object.node).*box);
    return object;
}

k::ProofTerm qed() {
    return k::ProofTerm::reflexivity();
}
k::ArithmeticCertificate farkas() {
    return k::ArithmeticCertificate{k::FarkasSum{}};
}
k::ArithmeticCertificate halves(k::ArithmeticCertificate at_most_zero, k::ArithmeticCertificate at_least_one) {
    return k::ArithmeticCertificate{k::IntegerSplit{{{0, 1}},
                                                    0,
                                                    k::Box<k::ArithmeticCertificate>{std::move(at_most_zero)},
                                                    k::Box<k::ArithmeticCertificate>{std::move(at_least_one)}}};
}
k::ArithmeticCertificate branches(k::ArithmeticCertificate first, k::ArithmeticCertificate second) {
    return k::ArithmeticCertificate{k::DisjunctionCases{0, k::Box<k::ArithmeticCertificate>{std::move(first)},
                                                        k::Box<k::ArithmeticCertificate>{std::move(second)}}};
}

enum class Ending : std::uint8_t { Accepted, Refused, Escaped };
struct Verdict {
    Ending ending = Ending::Escaped;
    k::RejectionKind kind = k::RejectionKind::CoreFailure;
    std::string detail;
};
// How a call of check ended. An exception that leaves check on an incomplete
// object is the defect, so it is reported rather than left to end the test.
Verdict verdict(const k::Proposition& goal, const k::ProofTerm& evidence, const k::CoreLimits& limits = {}) {
    try {
        const auto checked = k::check({}, goal, evidence, limits);
        if (checked.has_value()) {
            return {Ending::Accepted, k::RejectionKind::CoreFailure, {}};
        }
        return {Ending::Refused, checked.error().kind, checked.error().detail};
    } catch (const std::bad_variant_access&) {
        return {Ending::Escaped, k::RejectionKind::CoreFailure, "std::bad_variant_access"};
    } catch (const k::InvalidBoxAccess&) {
        return {Ending::Escaped, k::RejectionKind::CoreFailure, "InvalidBoxAccess"};
    }
}
bool refuses_goal(const k::Proposition& goal) {
    const Verdict result = verdict(goal, k::ProofTerm::reflexivity());
    return result.ending == Ending::Refused && result.kind == k::RejectionKind::MalformedProposition &&
           result.detail == kGoalGap;
}
bool refuses_proof(const k::Proposition& goal, const k::ProofTerm& evidence) {
    const Verdict result = verdict(goal, evidence);
    return result.ending == Ending::Refused && result.kind == k::RejectionKind::MalformedProofTerm &&
           result.detail == kProofGap;
}
} // namespace

CPPL_TEST(the_constructed_objects_are_the_incomplete_ones) {
    CPPL_CHECK(valueless_type().node.valueless_by_exception());
    CPPL_CHECK(valueless_term().node.valueless_by_exception());
    CPPL_CHECK(valueless_proposition().node.valueless_by_exception());
    CPPL_CHECK(valueless_proof().node.valueless_by_exception());
    CPPL_CHECK(valueless_certificate().node.valueless_by_exception());

    k::Proposition quantified = k::Proposition::for_all(u32, identity());
    auto& body = std::get<k::Forall>(quantified.node).body;
    CPPL_CHECK(body.get_if() != nullptr);
    take(body);
    CPPL_CHECK(body.get_if() == nullptr);
    // A copy of a valueless variant is valueless, so the object can be passed on.
    const k::Type original = valueless_type();
    CPPL_CHECK(k::Type(original).node.valueless_by_exception());
}

CPPL_TEST(whole_arguments_are_checked_as_before) {
    CPPL_CHECK(verdict(identity(), k::ProofTerm::reflexivity()).ending == Ending::Accepted);
    CPPL_CHECK(verdict(k::Proposition::for_all(u32, identity()),
                       k::ProofTerm::forall_introduction(u32, k::ProofTerm::reflexivity()))
                   .ending == Ending::Accepted);

    // A whole goal that is no well-formed proposition keeps its own refusal.
    const auto invalid = k::Type::integer(0, k::Signedness::Unsigned);
    const Verdict binder = verdict(k::Proposition::for_all(invalid, identity()),
                                   k::ProofTerm::forall_introduction(invalid, k::ProofTerm::reflexivity()));
    CPPL_CHECK(binder.ending == Ending::Refused);
    CPPL_CHECK(binder.kind == k::RejectionKind::MalformedProposition);
    CPPL_CHECK_EQ(binder.detail, std::string{"quantifier has an unsupported binder type"});

    // So does a whole goal nested deeper than the limit: the walk goes all the
    // way down, finds every object present and leaves the verdict to the check.
    k::Proposition deep = identity();
    for (std::uint32_t level = 0; level < 600; ++level) {
        deep = k::Proposition::for_all(u32, std::move(deep));
    }
    const Verdict nested = verdict(deep, k::ProofTerm::reflexivity());
    CPPL_CHECK(nested.ending == Ending::Refused);
    CPPL_CHECK(nested.kind == k::RejectionKind::MalformedProposition);
    CPPL_CHECK_EQ(nested.detail, std::string{"proposition nests deeper than the core allows"});
}

CPPL_TEST(the_depth_limit_is_refused_before_the_arguments_are_read) {
    k::CoreLimits limits;
    limits.max_term_depth = std::numeric_limits<std::uint32_t>::max();
    const Verdict result = verdict(valueless_proposition(), valueless_proof(), limits);
    CPPL_CHECK(result.ending == Ending::Refused);
    CPPL_CHECK(result.kind == k::RejectionKind::CoreFailure);
    CPPL_CHECK_EQ(result.detail, std::string{"depth limit leaves no room for a checked successor"});
}

CPPL_TEST(a_valueless_variant_in_the_goal_is_refused_by_value) {
    CPPL_CHECK(refuses_goal(valueless_proposition()));
    CPPL_CHECK(refuses_goal(k::Proposition::for_all(u32, valueless_proposition())));
    CPPL_CHECK(refuses_goal(k::Proposition::exists(u32, valueless_proposition())));
    CPPL_CHECK(refuses_goal(k::Proposition::implication(valueless_proposition(), identity())));
    CPPL_CHECK(refuses_goal(k::Proposition::implication(identity(), valueless_proposition())));
    CPPL_CHECK(refuses_goal(k::Proposition::conjunction(valueless_proposition(), identity())));
    CPPL_CHECK(refuses_goal(k::Proposition::conjunction(identity(), valueless_proposition())));
    CPPL_CHECK(refuses_goal(k::Proposition::disjunction(valueless_proposition(), identity())));
    CPPL_CHECK(refuses_goal(k::Proposition::disjunction(identity(), valueless_proposition())));

    // Types: a binder, the type of an equality, and a type below another.
    CPPL_CHECK(refuses_goal(k::Proposition::for_all(valueless_type(), identity())));
    CPPL_CHECK(refuses_goal(k::Proposition::exists(valueless_type(), identity())));
    CPPL_CHECK(refuses_goal(k::Proposition::equality(valueless_type(), zero(), zero())));
    const k::Type pair = k::Type::value("cppl:test:pair", {u32, valueless_type()});
    CPPL_CHECK(refuses_goal(k::Proposition::for_all(pair, identity())));
    CPPL_CHECK(refuses_goal(k::Proposition::for_all(k::Type::indexed(valueless_type(), 4), identity())));

    // Terms: either side, an argument, and the type a term carries.
    CPPL_CHECK(refuses_goal(k::Proposition::equality(u32, valueless_term(), zero())));
    CPPL_CHECK(refuses_goal(k::Proposition::equality(u32, zero(), valueless_term())));
    const k::Term call = k::Term::call(k::DefId{0}, {zero(), valueless_term()});
    CPPL_CHECK(refuses_goal(k::Proposition::equality(u32, call, zero())));
    CPPL_CHECK(refuses_goal(k::Proposition::equality(u32, sum(valueless_term(), zero()), zero())));
    CPPL_CHECK(refuses_goal(k::Proposition::equality(u32, k::Term::project(valueless_type(), 0, zero()), zero())));
    const k::Term element = k::Term::element(valueless_type(), zero(), zero());
    CPPL_CHECK(refuses_goal(k::Proposition::equality(u32, element, zero())));
}

CPPL_TEST(an_empty_box_in_the_goal_is_refused_as_a_malformed_proposition) {
    k::Proposition quantified = k::Proposition::for_all(u32, identity());
    take(std::get<k::Forall>(quantified.node).body);
    CPPL_CHECK(refuses_goal(quantified));

    k::Proposition existential = k::Proposition::exists(u32, identity());
    take(std::get<k::Exists>(existential.node).body);
    CPPL_CHECK(refuses_goal(existential));

    k::Proposition premise = k::Proposition::implication(identity(), identity());
    take(std::get<k::Implies>(premise.node).premise);
    CPPL_CHECK(refuses_goal(premise));
    k::Proposition conclusion = k::Proposition::implication(identity(), identity());
    take(std::get<k::Implies>(conclusion.node).conclusion);
    CPPL_CHECK(refuses_goal(conclusion));

    k::Proposition left = k::Proposition::conjunction(identity(), identity());
    take(std::get<k::And>(left.node).left);
    CPPL_CHECK(refuses_goal(left));
    k::Proposition right = k::Proposition::disjunction(identity(), identity());
    take(std::get<k::Or>(right.node).right);
    CPPL_CHECK(refuses_goal(right));
    CPPL_CHECK(refuses_goal(emptied(k::Proposition::conjunction(identity(), identity()), &k::And::right)));
    CPPL_CHECK(refuses_goal(emptied(k::Proposition::disjunction(identity(), identity()), &k::Or::left)));

    // The gap is found wherever it is, not only where a rule would read first.
    // The object is moved, since copying an empty Box throws at the caller.
    CPPL_CHECK(
        refuses_goal(k::Proposition::conjunction(identity(), k::Proposition::for_all(u32, std::move(quantified)))));
}

CPPL_TEST(a_valueless_variant_in_the_evidence_is_refused_by_value) {
    const k::Proposition goal = identity();
    CPPL_CHECK(refuses_proof(goal, valueless_proof()));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::forall_introduction(u32, valueless_proof())));
    CPPL_CHECK(
        refuses_proof(goal, k::ProofTerm::conjunction_introduction(k::ProofTerm::reflexivity(), valueless_proof())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::disjunction_introduction(valueless_proof(), false)));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::falsity_elimination(valueless_proof())));
    CPPL_CHECK(
        refuses_proof(goal, k::ProofTerm::unsigned_induction(u32, k::ProofTerm::reflexivity(), valueless_proof())));

    // A proposition, a term or a type a rule states.
    CPPL_CHECK(refuses_proof(
        goal, k::ProofTerm::implication_introduction(valueless_proposition(), k::ProofTerm::reflexivity())));
    CPPL_CHECK(refuses_proof(
        goal, k::ProofTerm::conjunction_elimination(valueless_proposition(), k::ProofTerm::reflexivity(), false)));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::forall_elimination(k::Proposition::for_all(u32, identity()),
                                                                    k::ProofTerm::reflexivity(), valueless_term())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::forall_introduction(valueless_type(), k::ProofTerm::reflexivity())));
    CPPL_CHECK(refuses_proof(
        goal, k::ProofTerm::existential_introduction(u32, valueless_term(), identity(), k::ProofTerm::reflexivity())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::equality_elimination(u32, zero(), valueless_term(), identity(),
                                                                      k::ProofTerm::reflexivity(),
                                                                      k::ProofTerm::reflexivity())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::conditional_elimination(valueless_type(), zero(), zero(), zero(),
                                                                         identity(), k::ProofTerm::reflexivity(),
                                                                         k::ProofTerm::reflexivity())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::float_fact(0, {u32, valueless_type()})));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::int_fact(0, {valueless_type()})));
}

CPPL_TEST(a_valueless_certificate_no_longer_escapes_as_bad_variant_access) {
    // The reproducer of RFC 0069: no fact, and a certificate left valueless.
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic({}, valueless_certificate())));

    // Below a split and below a case distinction.
    const k::ArithmeticCertificate leaf{k::FarkasSum{}};
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic(
                                             {}, k::ArithmeticCertificate{k::IntegerSplit{
                                                     {{0, 1}},
                                                     0,
                                                     k::Box<k::ArithmeticCertificate>{leaf},
                                                     k::Box<k::ArithmeticCertificate>{valueless_certificate()}}})));
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic(
                                             {}, k::ArithmeticCertificate{k::DisjunctionCases{
                                                     0, k::Box<k::ArithmeticCertificate>{valueless_certificate()},
                                                     k::Box<k::ArithmeticCertificate>{leaf}}})));

    // An empty Box in a certificate was a shape mismatch; it is the same refusal now.
    k::ArithmeticCertificate split{
        k::IntegerSplit{{{0, 1}}, 0, k::Box<k::ArithmeticCertificate>{leaf}, k::Box<k::ArithmeticCertificate>{leaf}}};
    take(std::get<k::IntegerSplit>(split.node).at_least_one);
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic({}, std::move(split))));

    // A fact: its proposition and its evidence. An object with an empty Box is
    // moved, since copying it throws at the caller.
    std::vector<k::ArithmeticFact> stated;
    stated.push_back(k::ArithmeticFact{valueless_proposition(), k::Box<k::ProofTerm>{k::ProofTerm::reflexivity()}});
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic(std::move(stated), leaf)));
    std::vector<k::ArithmeticFact> hollow;
    hollow.push_back(k::ArithmeticFact{identity(), k::Box<k::ProofTerm>{k::ProofTerm::reflexivity()}});
    take(hollow.back().evidence);
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic(std::move(hollow), leaf)));

    // A fact after a whole one, and a gap below the evidence of a fact.
    std::vector<k::ArithmeticFact> later;
    later.push_back(k::ArithmeticFact{identity(), k::Box<k::ProofTerm>{qed()}});
    later.push_back(k::ArithmeticFact{identity(), k::Box<k::ProofTerm>{k::ProofTerm::falsity_elimination(
                                                      k::ProofTerm::forall_introduction(valueless_type(), qed()))}});
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic(std::move(later), leaf)));
}

CPPL_TEST(a_gap_in_either_part_of_a_split_or_of_a_case_distinction_is_found) {
    const auto found = [](k::ArithmeticCertificate certificate) {
        return refuses_proof(identity(), k::ProofTerm::linear_arithmetic({}, std::move(certificate)));
    };
    CPPL_CHECK(found(halves(valueless_certificate(), farkas())));
    CPPL_CHECK(found(halves(farkas(), valueless_certificate())));
    CPPL_CHECK(found(branches(valueless_certificate(), farkas())));
    CPPL_CHECK(found(branches(farkas(), valueless_certificate())));
    CPPL_CHECK(found(emptied(halves(farkas(), farkas()), &k::IntegerSplit::at_most_zero)));
    CPPL_CHECK(found(emptied(halves(farkas(), farkas()), &k::IntegerSplit::at_least_one)));
    CPPL_CHECK(found(emptied(branches(farkas(), farkas()), &k::DisjunctionCases::first)));
    CPPL_CHECK(found(emptied(branches(farkas(), farkas()), &k::DisjunctionCases::second)));
    // Below whole certificates on both sides.
    CPPL_CHECK(
        found(halves(branches(farkas(), farkas()), branches(farkas(), halves(valueless_certificate(), farkas())))));
    CPPL_CHECK(found(branches(halves(farkas(), farkas()),
                              halves(emptied(branches(farkas(), farkas()), &k::DisjunctionCases::first), farkas()))));
}

// Every part of every alternative, one at a time. A part the visit passed over
// would let the object through to the code that reads it.
CPPL_TEST(a_gap_in_any_part_of_a_type_or_of_a_term_is_found) {
    const auto over = [](k::Type binder) {
        return refuses_goal(k::Proposition::for_all(std::move(binder), identity()));
    };
    CPPL_CHECK(over(valueless_type()));
    CPPL_CHECK(over(k::Type::indexed(valueless_type(), 4)));
    CPPL_CHECK(over(k::Type::value("cppl:test:pair", {valueless_type(), u32})));
    CPPL_CHECK(over(k::Type::value("cppl:test:pair", {u32, valueless_type()})));
    CPPL_CHECK(over(k::Type::value("cppl:test:outer",
                                   {u32, k::Type::indexed(k::Type::value("cppl:test:inner", {valueless_type()}), 2)})));

    const auto with = [](k::Term side) {
        return refuses_goal(k::Proposition::equality(u32, std::move(side), zero()));
    };
    CPPL_CHECK(with(valueless_term()));
    CPPL_CHECK(with(k::Term::call(k::DefId{0}, {valueless_term(), zero()})));
    CPPL_CHECK(with(k::Term::call(k::DefId{0}, {zero(), valueless_term()})));
    CPPL_CHECK(with(sum(valueless_term(), zero())));
    CPPL_CHECK(with(sum(zero(), valueless_term())));
    CPPL_CHECK(with(k::Term::project(valueless_type(), 0, zero())));
    CPPL_CHECK(with(k::Term::project(u32, 0, valueless_term())));
    CPPL_CHECK(with(k::Term::element(valueless_type(), zero(), zero())));
    CPPL_CHECK(with(k::Term::element(u32, valueless_term(), zero())));
    CPPL_CHECK(with(k::Term::element(u32, zero(), valueless_term())));
    CPPL_CHECK(with(k::Term::float_primitive(k::FloatOp::FNeg, valueless_type(), {zero()})));
    CPPL_CHECK(with(k::Term::float_primitive(k::FloatOp::FAdd, u32, {valueless_term(), zero()})));
    CPPL_CHECK(with(k::Term::float_primitive(k::FloatOp::FAdd, u32, {zero(), valueless_term()})));
    // Below terms of three kinds, and in a type a term below carries.
    CPPL_CHECK(with(sum(zero(), k::Term::call(k::DefId{0}, {k::Term::project(u32, 0, valueless_term())}))));
    CPPL_CHECK(with(sum(k::Term::element(u32, k::Term::project(valueless_type(), 0, zero()), zero()), zero())));
}

CPPL_TEST(a_valueless_variant_in_any_part_of_any_rule_is_found) {
    using Rule = k::ProofTerm;
    const auto found = [](const k::ProofTerm& evidence) {
        return refuses_proof(identity(), evidence);
    };
    const auto none = valueless_proof;
    const auto no_claim = valueless_proposition;
    const auto no_term = valueless_term;
    const auto no_type = valueless_type;
    const auto claim = identity;

    CPPL_CHECK(found(Rule::forall_introduction(no_type(), qed())));
    CPPL_CHECK(found(Rule::forall_introduction(u32, none())));
    CPPL_CHECK(found(Rule::forall_elimination(no_claim(), qed(), zero())));
    CPPL_CHECK(found(Rule::forall_elimination(claim(), none(), zero())));
    CPPL_CHECK(found(Rule::forall_elimination(claim(), qed(), no_term())));
    CPPL_CHECK(found(Rule::implication_introduction(no_claim(), qed())));
    CPPL_CHECK(found(Rule::implication_introduction(claim(), none())));
    CPPL_CHECK(found(Rule::implication_elimination(no_claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::implication_elimination(claim(), none(), qed())));
    CPPL_CHECK(found(Rule::implication_elimination(claim(), qed(), none())));
    CPPL_CHECK(found(Rule::conjunction_introduction(none(), qed())));
    CPPL_CHECK(found(Rule::conjunction_introduction(qed(), none())));
    CPPL_CHECK(found(Rule::conjunction_elimination(no_claim(), qed(), true)));
    CPPL_CHECK(found(Rule::conjunction_elimination(claim(), none(), true)));
    CPPL_CHECK(found(Rule::disjunction_introduction(none(), true)));
    CPPL_CHECK(found(Rule::disjunction_elimination(no_claim(), qed(), qed(), qed())));
    CPPL_CHECK(found(Rule::disjunction_elimination(claim(), none(), qed(), qed())));
    CPPL_CHECK(found(Rule::disjunction_elimination(claim(), qed(), none(), qed())));
    CPPL_CHECK(found(Rule::disjunction_elimination(claim(), qed(), qed(), none())));
    CPPL_CHECK(found(Rule::falsity_elimination(none())));
    CPPL_CHECK(found(Rule::unsigned_induction(no_type(), qed(), qed())));
    CPPL_CHECK(found(Rule::unsigned_induction(u32, none(), qed())));
    CPPL_CHECK(found(Rule::unsigned_induction(u32, qed(), none())));
    CPPL_CHECK(found(Rule::existential_introduction(no_type(), zero(), claim(), qed())));
    CPPL_CHECK(found(Rule::existential_introduction(u32, no_term(), claim(), qed())));
    CPPL_CHECK(found(Rule::existential_introduction(u32, zero(), no_claim(), qed())));
    CPPL_CHECK(found(Rule::existential_introduction(u32, zero(), claim(), none())));
    CPPL_CHECK(found(Rule::existential_elimination(no_claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::existential_elimination(claim(), none(), qed())));
    CPPL_CHECK(found(Rule::existential_elimination(claim(), qed(), none())));
    CPPL_CHECK(found(Rule::equality_elimination(no_type(), zero(), zero(), claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::equality_elimination(u32, no_term(), zero(), claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::equality_elimination(u32, zero(), no_term(), claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::equality_elimination(u32, zero(), zero(), no_claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::equality_elimination(u32, zero(), zero(), claim(), none(), qed())));
    CPPL_CHECK(found(Rule::equality_elimination(u32, zero(), zero(), claim(), qed(), none())));
    CPPL_CHECK(found(Rule::conditional_elimination(no_type(), zero(), zero(), zero(), claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::conditional_elimination(u32, no_term(), zero(), zero(), claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::conditional_elimination(u32, zero(), no_term(), zero(), claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::conditional_elimination(u32, zero(), zero(), no_term(), claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::conditional_elimination(u32, zero(), zero(), zero(), no_claim(), qed(), qed())));
    CPPL_CHECK(found(Rule::conditional_elimination(u32, zero(), zero(), zero(), claim(), none(), qed())));
    CPPL_CHECK(found(Rule::conditional_elimination(u32, zero(), zero(), zero(), claim(), qed(), none())));
    CPPL_CHECK(found(Rule::float_fact(0, {no_type(), u32})));
    CPPL_CHECK(found(Rule::float_fact(0, {u32, no_type()})));
    CPPL_CHECK(found(Rule::int_fact(0, {no_type(), u32})));
    CPPL_CHECK(found(Rule::int_fact(0, {u32, no_type()})));

    // A gap below what a rule states: in a type or a term of a proposition, and
    // in a rule below two others.
    CPPL_CHECK(found(Rule::forall_elimination(k::Proposition::for_all(no_type(), claim()), qed(), zero())));
    CPPL_CHECK(found(Rule::implication_introduction(k::Proposition::equality(u32, zero(), no_term()), qed())));
    CPPL_CHECK(found(Rule::conjunction_introduction(
        qed(), Rule::disjunction_introduction(Rule::existential_elimination(claim(), qed(), none()), false))));
}

CPPL_TEST(an_empty_box_in_any_part_of_any_rule_is_found) {
    using Rule = k::ProofTerm;
    const auto found = [](const k::ProofTerm& evidence) {
        return refuses_proof(identity(), evidence);
    };
    const auto claim = identity;

    CPPL_CHECK(found(emptied(Rule::forall_introduction(u32, qed()), &k::ForallIntroduction::body)));
    const auto instance = [&] {
        return Rule::forall_elimination(claim(), qed(), zero());
    };
    CPPL_CHECK(found(emptied(instance(), &k::ForallElimination::quantified)));
    CPPL_CHECK(found(emptied(instance(), &k::ForallElimination::evidence)));
    const auto assumed = [&] {
        return Rule::implication_introduction(claim(), qed());
    };
    CPPL_CHECK(found(emptied(assumed(), &k::ImplicationIntroduction::premise)));
    CPPL_CHECK(found(emptied(assumed(), &k::ImplicationIntroduction::body)));
    const auto applied = [&] {
        return Rule::implication_elimination(claim(), qed(), qed());
    };
    CPPL_CHECK(found(emptied(applied(), &k::ImplicationElimination::implication)));
    CPPL_CHECK(found(emptied(applied(), &k::ImplicationElimination::evidence)));
    CPPL_CHECK(found(emptied(applied(), &k::ImplicationElimination::premise)));
    const auto both = [] {
        return Rule::conjunction_introduction(qed(), qed());
    };
    CPPL_CHECK(found(emptied(both(), &k::ConjunctionIntroduction::left)));
    CPPL_CHECK(found(emptied(both(), &k::ConjunctionIntroduction::right)));
    const auto one = [&] {
        return Rule::conjunction_elimination(claim(), qed(), false);
    };
    CPPL_CHECK(found(emptied(one(), &k::ConjunctionElimination::conjunction)));
    CPPL_CHECK(found(emptied(one(), &k::ConjunctionElimination::evidence)));
    CPPL_CHECK(found(emptied(Rule::disjunction_introduction(qed(), false), &k::DisjunctionIntroduction::evidence)));
    const auto either = [&] {
        return Rule::disjunction_elimination(claim(), qed(), qed(), qed());
    };
    CPPL_CHECK(found(emptied(either(), &k::DisjunctionElimination::disjunction)));
    CPPL_CHECK(found(emptied(either(), &k::DisjunctionElimination::evidence)));
    CPPL_CHECK(found(emptied(either(), &k::DisjunctionElimination::left_case)));
    CPPL_CHECK(found(emptied(either(), &k::DisjunctionElimination::right_case)));
    CPPL_CHECK(found(emptied(Rule::falsity_elimination(qed()), &k::FalsityElimination::evidence)));
    const auto induction = [] {
        return Rule::unsigned_induction(u32, qed(), qed());
    };
    CPPL_CHECK(found(emptied(induction(), &k::UnsignedInduction::base)));
    CPPL_CHECK(found(emptied(induction(), &k::UnsignedInduction::step)));
    const auto witnessed = [&] {
        return Rule::existential_introduction(u32, zero(), claim(), qed());
    };
    CPPL_CHECK(found(emptied(witnessed(), &k::ExistentialIntroduction::body)));
    CPPL_CHECK(found(emptied(witnessed(), &k::ExistentialIntroduction::evidence)));
    const auto opened = [&] {
        return Rule::existential_elimination(claim(), qed(), qed());
    };
    CPPL_CHECK(found(emptied(opened(), &k::ExistentialElimination::existential)));
    CPPL_CHECK(found(emptied(opened(), &k::ExistentialElimination::evidence)));
    CPPL_CHECK(found(emptied(opened(), &k::ExistentialElimination::consequence)));
    const auto rewritten = [&] {
        return Rule::equality_elimination(u32, zero(), zero(), claim(), qed(), qed());
    };
    CPPL_CHECK(found(emptied(rewritten(), &k::EqualityElimination::motive)));
    CPPL_CHECK(found(emptied(rewritten(), &k::EqualityElimination::equality)));
    CPPL_CHECK(found(emptied(rewritten(), &k::EqualityElimination::evidence)));
    const auto chosen = [&] {
        return Rule::conditional_elimination(u32, zero(), zero(), zero(), claim(), qed(), qed());
    };
    CPPL_CHECK(found(emptied(chosen(), &k::ConditionalElimination::motive)));
    CPPL_CHECK(found(emptied(chosen(), &k::ConditionalElimination::true_case)));
    CPPL_CHECK(found(emptied(chosen(), &k::ConditionalElimination::false_case)));
}

// What waits to be visited does not depend on how much waits: many parts of
// one variant, and many variants one below another.
CPPL_TEST(a_gap_is_found_in_a_wide_and_in_a_long_object) {
    std::vector<k::Term> arguments(300, zero());
    arguments.push_back(valueless_term());
    arguments.insert(arguments.end(), 300, zero());
    CPPL_CHECK(refuses_goal(k::Proposition::equality(u32, k::Term::call(k::DefId{0}, std::move(arguments)), zero())));

    k::ProofTerm chain = valueless_proof();
    k::Proposition nested = k::Proposition::equality(u32, valueless_term(), zero());
    for (std::uint32_t level = 0; level < 2000; ++level) {
        chain = k::ProofTerm::conjunction_introduction(qed(), std::move(chain));
        nested = k::Proposition::conjunction(identity(), std::move(nested));
    }
    CPPL_CHECK(refuses_proof(identity(), chain));
    CPPL_CHECK(refuses_goal(nested));
}

CPPL_TEST(an_empty_box_in_the_evidence_is_refused_as_a_malformed_proof_term) {
    const k::Proposition goal = k::Proposition::for_all(u32, identity());
    k::ProofTerm introduction = k::ProofTerm::forall_introduction(u32, k::ProofTerm::reflexivity());
    take(std::get<k::ForallIntroduction>(introduction.node).body);
    CPPL_CHECK(refuses_proof(goal, introduction));

    k::ProofTerm stated = k::ProofTerm::implication_introduction(identity(), k::ProofTerm::reflexivity());
    take(std::get<k::ImplicationIntroduction>(stated.node).premise);
    CPPL_CHECK(refuses_proof(k::Proposition::implication(identity(), identity()), stated));

    k::ProofTerm cases = k::ProofTerm::disjunction_elimination(k::Proposition::disjunction(identity(), identity()),
                                                               k::ProofTerm::reflexivity(), k::ProofTerm::reflexivity(),
                                                               k::ProofTerm::reflexivity());
    take(std::get<k::DisjunctionElimination>(cases.node).right_case);
    CPPL_CHECK(refuses_proof(identity(), cases));

    // Below a rule that the goal does not even ask for.
    CPPL_CHECK(refuses_proof(
        identity(), k::ProofTerm::conjunction_introduction(k::ProofTerm::reflexivity(), std::move(introduction))));
}

CPPL_TEST(a_gap_in_the_goal_is_named_before_one_in_the_evidence) {
    const Verdict result = verdict(valueless_proposition(), valueless_proof());
    CPPL_CHECK(result.ending == Ending::Refused);
    CPPL_CHECK(result.kind == k::RejectionKind::MalformedProposition);
    CPPL_CHECK_EQ(result.detail, kGoalGap);
}

CPPL_TEST(define_refuses_a_valueless_type_or_body_and_keeps_the_context) {
    const auto body = [] {
        return k::Term::literal(u32.integer_type(), 0);
    };
    const auto refused = [](k::Context& context, k::Definition definition, k::CoreErrorKind kind,
                            const std::string& detail) {
        try {
            const auto defined = context.define(std::move(definition));
            return !defined.has_value() && defined.error().kind == kind &&
                   (detail.empty() || defined.error().detail == detail);
        } catch (const std::bad_variant_access&) {
            return false;
        }
    };
    const std::string type_gap = "definition holds a valueless type";
    const std::string body_gap = "definition body holds a valueless term or type";
    k::Context context;
    // What was accepted in the context before stays evidence in it for as long
    // as the context is as it was.
    const auto earlier = k::check(context, identity(), qed(), {});
    CPPL_CHECK(earlier.has_value());
    const auto in_type = [&](std::vector<k::Type> parameters, k::Type result) {
        return refused(context, k::Definition{k::DefId{0}, "type", std::move(parameters), std::move(result), body()},
                       k::CoreErrorKind::MalformedType, type_gap);
    };
    CPPL_CHECK(in_type({valueless_type()}, u32));
    CPPL_CHECK(in_type({u32, valueless_type()}, u32));
    CPPL_CHECK(in_type({valueless_type(), u32, u32}, u32));
    CPPL_CHECK(in_type({}, valueless_type()));
    CPPL_CHECK(in_type({u32}, valueless_type()));
    CPPL_CHECK(in_type({k::Type::indexed(valueless_type(), 2)}, u32));
    CPPL_CHECK(in_type({k::Type::value("cppl:test:pair", {u32, valueless_type()})}, u32));
    CPPL_CHECK(in_type({}, k::Type::value("cppl:test:pair", {k::Type::indexed(valueless_type(), 2), u32})));
    const auto in_body = [&](k::Term term) {
        return refused(context, k::Definition{k::DefId{0}, "body", {u32}, u32, std::move(term)},
                       k::CoreErrorKind::MalformedPrimitive, body_gap);
    };
    CPPL_CHECK(in_body(valueless_term()));
    CPPL_CHECK(in_body(sum(body(), valueless_term())));
    CPPL_CHECK(in_body(sum(valueless_term(), body())));
    CPPL_CHECK(in_body(k::Term::call(k::DefId{7}, {body(), valueless_term()})));
    CPPL_CHECK(in_body(k::Term::project(valueless_type(), 0, body())));
    CPPL_CHECK(in_body(k::Term::project(u32, 0, valueless_term())));
    CPPL_CHECK(in_body(k::Term::element(valueless_type(), body(), body())));
    CPPL_CHECK(in_body(k::Term::element(u32, body(), valueless_term())));
    CPPL_CHECK(in_body(k::Term::float_primitive(k::FloatOp::FNeg, valueless_type(), {body()})));
    CPPL_CHECK(in_body(k::Term::float_primitive(k::FloatOp::FNeg, u32, {valueless_term()})));
    CPPL_CHECK(in_body(sum(body(), k::Term::project(k::Type::indexed(valueless_type(), 2), 0, body()))));
    // A gap in a type is named before one in the body.
    CPPL_CHECK(refused(context, k::Definition{k::DefId{0}, "both", {valueless_type()}, u32, valueless_term()},
                       k::CoreErrorKind::MalformedType, type_gap));
    CPPL_CHECK_EQ(context.definition_count(), 0u);
    CPPL_CHECK(earlier->matches_context(context));

    // The context is as it was: the same identifier is still free, and a whole
    // definition is admitted as before. That changes the context, and what was
    // accepted before is evidence in it no longer.
    CPPL_CHECK(context.define(k::Definition{k::DefId{0}, "zero", {}, u32, body()}).has_value());
    CPPL_CHECK_EQ(context.definition_count(), 1u);
    CPPL_CHECK(!earlier->matches_context(context));

    // An identifier already taken is still the first refusal.
    CPPL_CHECK(refused(context, k::Definition{k::DefId{0}, "again", {}, u32, valueless_term()},
                       k::CoreErrorKind::DuplicateDefinition, {}));
    CPPL_CHECK_EQ(context.definition_count(), 1u);
}

// RFC 0069, part B: the two public functions over terms.
CPPL_TEST(type_of_refuses_a_valueless_term_or_type_by_value) {
    const auto refused = [](std::span<const k::Type> locals, const k::Term& term) {
        try {
            const auto type = k::type_of({}, locals, term);
            return !type.has_value() && type.error().kind == k::CoreErrorKind::MalformedPrimitive &&
                   type.error().detail == "term or local type holds a valueless variant";
        } catch (const std::bad_variant_access&) {
            return false;
        }
    };
    CPPL_CHECK(refused({}, valueless_term()));
    CPPL_CHECK(refused({}, sum(zero(), valueless_term())));
    CPPL_CHECK(refused({}, k::Term::project(valueless_type(), 0, zero())));
    const k::Type local = valueless_type();
    CPPL_CHECK(refused({&local, 1}, k::Term::variable(k::VarIndex{0})));

    // A binder that the term does not name is not read, as before.
    const auto closed = k::type_of({}, {&local, 1}, zero());
    CPPL_CHECK(closed.has_value());
    CPPL_CHECK(*closed == u32);
}

CPPL_TEST(normalize_refuses_a_valueless_term_by_value) {
    const auto refused = [](const k::Term& term) {
        try {
            const auto normal = k::normalize({}, term, {});
            return !normal.has_value() && normal.error().kind == k::CoreErrorKind::MalformedPrimitive &&
                   normal.error().detail == "term holds a valueless variant";
        } catch (const std::bad_variant_access&) {
            return false;
        }
    };
    CPPL_CHECK(refused(valueless_term()));
    CPPL_CHECK(refused(sum(zero(), valueless_term())));
    const auto normal = k::normalize({}, zero(), {});
    CPPL_CHECK(normal.has_value());
    CPPL_CHECK(*normal == zero());
}
