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
    try {
        node.template emplace<Alternative>(Throws<Alternative>{});
    } catch (const Interrupted&) {
    }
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

enum class Ending { Accepted, Refused, Escaped };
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
    const k::Type copied = valueless_type();
    const k::Type again = copied;
    CPPL_CHECK(again.node.valueless_by_exception());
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

    // The gap is found wherever it is, not only where a rule would read first.
    // The object is moved, since copying an empty Box throws at the caller.
    CPPL_CHECK(refuses_goal(
        k::Proposition::conjunction(identity(), k::Proposition::for_all(u32, std::move(quantified)))));
}

CPPL_TEST(a_valueless_variant_in_the_evidence_is_refused_by_value) {
    const k::Proposition goal = identity();
    CPPL_CHECK(refuses_proof(goal, valueless_proof()));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::forall_introduction(u32, valueless_proof())));
    CPPL_CHECK(refuses_proof(
        goal, k::ProofTerm::conjunction_introduction(k::ProofTerm::reflexivity(), valueless_proof())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::disjunction_introduction(valueless_proof(), false)));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::falsity_elimination(valueless_proof())));
    CPPL_CHECK(refuses_proof(
        goal, k::ProofTerm::unsigned_induction(u32, k::ProofTerm::reflexivity(), valueless_proof())));

    // A proposition, a term or a type a rule states.
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::implication_introduction(valueless_proposition(),
                                                                         k::ProofTerm::reflexivity())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::conjunction_elimination(valueless_proposition(),
                                                                        k::ProofTerm::reflexivity(), false)));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::forall_elimination(k::Proposition::for_all(u32, identity()),
                                                                   k::ProofTerm::reflexivity(), valueless_term())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::forall_introduction(valueless_type(), k::ProofTerm::reflexivity())));
    CPPL_CHECK(refuses_proof(goal, k::ProofTerm::existential_introduction(u32, valueless_term(), identity(),
                                                                         k::ProofTerm::reflexivity())));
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
    CPPL_CHECK(refuses_proof(
        identity(),
        k::ProofTerm::linear_arithmetic({}, k::ArithmeticCertificate{k::IntegerSplit{
                                                {{0, 1}},
                                                0,
                                                k::Box<k::ArithmeticCertificate>{leaf},
                                                k::Box<k::ArithmeticCertificate>{valueless_certificate()}}})));
    CPPL_CHECK(refuses_proof(
        identity(),
        k::ProofTerm::linear_arithmetic({}, k::ArithmeticCertificate{k::DisjunctionCases{
                                                0,
                                                k::Box<k::ArithmeticCertificate>{valueless_certificate()},
                                                k::Box<k::ArithmeticCertificate>{leaf}}})));

    // An empty Box in a certificate was a shape mismatch; it is the same refusal now.
    k::ArithmeticCertificate split{k::IntegerSplit{
        {{0, 1}}, 0, k::Box<k::ArithmeticCertificate>{leaf}, k::Box<k::ArithmeticCertificate>{leaf}}};
    take(std::get<k::IntegerSplit>(split.node).at_least_one);
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic({}, std::move(split))));

    // A fact: its proposition and its evidence. An object with an empty Box is
    // moved, since copying it throws at the caller.
    std::vector<k::ArithmeticFact> stated;
    stated.push_back(k::ArithmeticFact{valueless_proposition(), k::Box<k::ProofTerm>{k::ProofTerm::reflexivity()}});
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic(std::move(stated), leaf)));
    std::vector<k::ArithmeticFact> emptied;
    emptied.push_back(k::ArithmeticFact{identity(), k::Box<k::ProofTerm>{k::ProofTerm::reflexivity()}});
    take(emptied.back().evidence);
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::linear_arithmetic(std::move(emptied), leaf)));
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
    CPPL_CHECK(refuses_proof(identity(), k::ProofTerm::conjunction_introduction(k::ProofTerm::reflexivity(),
                                                                               std::move(introduction))));
}

CPPL_TEST(a_gap_in_the_goal_is_named_before_one_in_the_evidence) {
    const Verdict result = verdict(valueless_proposition(), valueless_proof());
    CPPL_CHECK(result.ending == Ending::Refused);
    CPPL_CHECK(result.kind == k::RejectionKind::MalformedProposition);
    CPPL_CHECK_EQ(result.detail, kGoalGap);
}

CPPL_TEST(define_refuses_a_valueless_type_or_body_and_keeps_the_context) {
    const auto body = [] { return k::Term::literal(u32.integer_type(), 0); };
    const auto refused = [](k::Context& context, k::Definition definition, k::CoreErrorKind kind) {
        try {
            const auto defined = context.define(std::move(definition));
            return !defined.has_value() && defined.error().kind == kind;
        } catch (const std::bad_variant_access&) {
            return false;
        }
    };
    k::Context context;
    CPPL_CHECK(refused(context, k::Definition{k::DefId{0}, "parameter", {u32, valueless_type()}, u32, body()},
                       k::CoreErrorKind::MalformedType));
    CPPL_CHECK(refused(context, k::Definition{k::DefId{0}, "result", {}, valueless_type(), body()},
                       k::CoreErrorKind::MalformedType));
    CPPL_CHECK(refused(context,
                       k::Definition{k::DefId{0}, "nested", {k::Type::indexed(valueless_type(), 2)}, u32, body()},
                       k::CoreErrorKind::MalformedType));
    CPPL_CHECK(refused(context, k::Definition{k::DefId{0}, "body", {}, u32, valueless_term()},
                       k::CoreErrorKind::MalformedPrimitive));
    CPPL_CHECK(refused(context, k::Definition{k::DefId{0}, "argument", {}, u32, sum(body(), valueless_term())},
                       k::CoreErrorKind::MalformedPrimitive));
    CPPL_CHECK(refused(context,
                       k::Definition{k::DefId{0}, "carried", {}, u32, k::Term::project(valueless_type(), 0, body())},
                       k::CoreErrorKind::MalformedPrimitive));
    CPPL_CHECK_EQ(context.definition_count(), 0u);

    // The context is as it was: the same identifier is still free, and a whole
    // definition is admitted as before.
    CPPL_CHECK(context.define(k::Definition{k::DefId{0}, "zero", {}, u32, body()}).has_value());
    CPPL_CHECK_EQ(context.definition_count(), 1u);

    // An identifier already taken is still the first refusal.
    CPPL_CHECK(refused(context, k::Definition{k::DefId{0}, "again", {}, u32, valueless_term()},
                       k::CoreErrorKind::DuplicateDefinition));
    CPPL_CHECK_EQ(context.definition_count(), 1u);
}

// RFC 0069, part B: the two public functions over terms.
CPPL_TEST(type_of_refuses_a_valueless_term_or_type_by_value) {
    const auto refused = [](std::span<const k::Type> locals, const k::Term& term) {
        try {
            const auto type = k::type_of({}, locals, term);
            return !type.has_value() && type.error().kind == k::CoreErrorKind::MalformedPrimitive;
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
            return !normal.has_value() && normal.error().kind == k::CoreErrorKind::MalformedPrimitive;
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
