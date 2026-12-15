#pragma once

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel {

struct ProofTerm;

// refl : Eq<T>(a, b), admissible only when a and b are definitionally equal
// (SPEC.md 16). The kernel decides definitional equality itself; the producer
// of the evidence has no say in it.
struct Reflexivity {
    friend bool operator==(const Reflexivity&, const Reflexivity&) = default;
};

// Introduction of a universal quantifier: evidence for the body under an
// arbitrary inhabitant of `binder`. The binder is restated by the evidence and
// is checked against the goal.
struct ForallIntroduction {
    Type binder;
    Box<ProofTerm> body;

    friend bool operator==(const ForallIntroduction&, const ForallIntroduction&) = default;
};

// Elimination of a universal quantifier: evidence for `quantified`, used at one
// particular `argument` (SPEC.md 8).
//
// The evidence restates the proposition it is eliminated from, because nothing
// else in a proof term records it. That restatement is checked, never believed:
// the kernel verifies the evidence against it, verifies it is quantified,
// verifies the argument inhabits the quantified type, and derives the resulting
// proposition itself by substitution.
struct ForallElimination {
    Box<Proposition> quantified;
    Box<ProofTerm> evidence;
    Term argument;

    friend bool operator==(const ForallElimination&, const ForallElimination&) = default;
};

// A premise the proof may use, counted outwards from the most recently
// introduced one. Hypotheses have their own indices: they are proof-level
// bindings and never denote a term variable.
struct HypothesisIndex {
    std::uint32_t value = 0;

    friend bool operator==(const HypothesisIndex&, const HypothesisIndex&) = default;
};

// Use of a premise standing in the proof context (GRAMMAR.md 5.4).
//
// A hypothesis is not an assumption the kernel grants: it exists only because
// an enclosing implication introduction put it there, and the kernel checks
// that the premise it names really is the goal.
struct Hypothesis {
    HypothesisIndex index;

    friend bool operator==(const Hypothesis&, const Hypothesis&) = default;
};

// Introduction of an implication: evidence for the conclusion, free to use the
// premise. The premise is restated by the evidence and is checked against the
// goal, exactly as a universal introduction restates its binder.
struct ImplicationIntroduction {
    Box<Proposition> premise;
    Box<ProofTerm> body;

    friend bool operator==(const ImplicationIntroduction&, const ImplicationIntroduction&) = default;
};

// Elimination of an implication: evidence for `premise -> conclusion` together
// with evidence for the premise (SPEC.md 8.2).
//
// Like universal elimination, the implication eliminated from is restated so
// that the kernel can check that step itself rather than infer it. Both pieces
// of evidence are checked; the conclusion is then the kernel's own.
struct ImplicationElimination {
    Box<Proposition> implication;
    Box<ProofTerm> evidence;
    Box<ProofTerm> premise;

    friend bool operator==(const ImplicationElimination&, const ImplicationElimination&) = default;
};

// Introduction of a conjunction: evidence for each side (SPEC.md 7.6).
//
//     p : A      q : B
//     ----------------
//         A /\ B
//
// The goal states both sides, so neither is restated here: the kernel takes
// them from the goal and checks each piece of evidence against its own side.
struct ConjunctionIntroduction {
    Box<ProofTerm> left;
    Box<ProofTerm> right;

    friend bool operator==(const ConjunctionIntroduction&, const ConjunctionIntroduction&) = default;
};

// Elimination of a conjunction: either side of it (SPEC.md 7.6).
//
//     p : A /\ B          p : A /\ B
//     ----------          ----------
//         A                   B
//
// The conjunction eliminated from is restated, as universal and implication
// elimination restate theirs, because the goal names only the side taken and
// the other side cannot be recovered from it. The kernel checks the evidence
// against the restated conjunction and then checks that the chosen side is the
// goal, so a wrong restatement can only fail.
struct ConjunctionElimination {
    Box<Proposition> conjunction;
    Box<ProofTerm> evidence;
    bool right = false;

    friend bool operator==(const ConjunctionElimination&, const ConjunctionElimination&) = default;
};

// Introduction of a disjunction: evidence for one of its sides (SPEC.md 7.8).
//
//     p : A              p : B
//     ------------       ------------
//       A \/ B             A \/ B
//
// The goal states both sides, so neither is restated here: the kernel takes the
// selected side from the goal and checks the evidence against it. Establishing
// one side is the only way in; nothing here decides which side is true.
struct DisjunctionIntroduction {
    Box<ProofTerm> evidence;
    bool right = false;

    friend bool operator==(const DisjunctionIntroduction&, const DisjunctionIntroduction&) = default;
};

// Elimination of a disjunction: the goal, proven under each side (SPEC.md 7.8).
//
//     p : A \/ B      q : A -> C      r : B -> C
//     ------------------------------------------
//                        C
//
// The disjunction eliminated from is restated, as the other eliminations restate
// theirs, because the goal names neither side. The kernel checks the evidence
// against the restatement and then checks each case against its own side of it,
// so a case that covers the wrong side, or a restatement that is not what the
// evidence establishes, can only fail. Nothing here learns which side holds.
struct DisjunctionElimination {
    Box<Proposition> disjunction;
    Box<ProofTerm> evidence;
    Box<ProofTerm> left_case;
    Box<ProofTerm> right_case;

    friend bool operator==(const DisjunctionElimination&, const DisjunctionElimination&) = default;
};

// Elimination of falsity (FOUNDATIONS.md 26): evidence for `False` establishes
// any goal.
//
//     p : False
//     ---------
//         P
//
// Only the evidence is checked, against `False` itself; the goal is whatever is
// being proved, which the checker has already found well formed. Nothing here
// introduces `False`, so this rule can do no more than the evidence under it
// already did: every premise that evidence rests on is checked where it stands.
struct FalsityElimination {
    Box<ProofTerm> evidence;

    friend bool operator==(const FalsityElimination&, const FalsityElimination&) = default;
};

// Induction over a finite unsigned machine type or the guarded mathematical
// naturals (FOUNDATIONS.md 74, SPEC.md INDUCT-001 through INDUCT-003).
// The legacy constructor name and serialization tag are retained. For @N,
// the goal is forall n : z. (0 <= n) -> P(n), and the premises are P(0)
// and forall n : z. (0 <= n) -> P(n) -> P(n+1). The checker recognizes
// the guard itself; neither the proof producer nor the evidence can omit it.
//
//     base : P(0)      step : forall n : T. n < max(T) -> P(n) -> P(n + 1)
//     ---------------------------------------------------------------------
//                           forall n : T. P(n)
//
// `T` is an unsigned machine integer type, so its values are exactly
// 0, 1, ..., max(T) and each is reached from 0 by at most max(T) successor
// steps; that finite chain is the whole justification, and it is why no
// termination argument is needed for the rule itself.
//
// The goal states the motive P, so nothing about it is restated here but the
// binder, which is checked against the goal exactly as a universal
// introduction's is. Both premises are derived by the kernel, never supplied:
// the base case by its own substitution of zero, and the step with its range
// premise, under which `n + 1` wraps nothing (INDUCT-003, INTERACT-026). The
// hypothesis `P(n)` exists only inside the step's evidence, where the
// implication introduction that states it puts it. Signed machine types,
// unguarded mathematical integers, abstract values and indexed domains have
// no principle here (INDUCT-004), so the rule refuses them.
struct UnsignedInduction {
    Type binder;
    Box<ProofTerm> base;
    Box<ProofTerm> step;

    friend bool operator==(const UnsignedInduction&, const UnsignedInduction&) = default;
};

// Introduction of an existential (SPEC.md 9, EXISTS-001, EXISTS-003).
//
//     t : T      e : P[t]
//     -------------------
//     exists x : T. P(x)
//
// The evidence names a concrete witness `t`; there is no other way to establish
// an existential. The binder and body are restated, and the kernel checks the
// witness inhabits the binder, checks `evidence` against the body with the
// witness substituted for its bound variable, and compares the existential it
// rebuilds from the restatement with the goal. A wrong witness therefore leaves
// `evidence` to prove a false instance, which it cannot.
struct ExistentialIntroduction {
    Type binder;
    Term witness;
    Box<Proposition> body;
    Box<ProofTerm> evidence;

    friend bool operator==(const ExistentialIntroduction&, const ExistentialIntroduction&) = default;
};

// Elimination of an existential (SPEC.md 9).
//
//     e1 : exists x : T. P(x)      e2 : forall x : T. P(x) -> Q
//     ---------------------------------------------------------
//                               Q
//
// The existential is restated, as the other eliminations restate theirs, and
// `evidence` is checked against it. The premise `consequence` owes is derived by
// the kernel from that restatement and the goal (existential_premise below),
// never supplied: Q is lifted past the new binder, so it cannot mention the
// witness, and the consequence must hold for every inhabitant of T that
// satisfies P. Nothing here learns which witness the evidence named.
struct ExistentialElimination {
    Box<Proposition> existential;
    Box<ProofTerm> evidence;
    Box<ProofTerm> consequence;

    friend bool operator==(const ExistentialElimination&, const ExistentialElimination&) = default;
};

// Elimination of an equality: evidence transported through a proposition
// context (SPEC.md 7.2).
//
//     e : a = b      p : C[b]
//     ------------------------
//           C[a]
//
// `motive` is the context C[-], stated with its hole as the innermost bound
// variable, exactly like the body of a Forall. The kernel fills it itself, by
// the same substitution it uses for universal elimination: it checks `equality`
// against `a = b`, checks `evidence` against C[b], and derives C[a].
//
// Which occurrences of a term a context abstracts is a question about what the
// author meant, so the context is given rather than searched for here. Nothing
// about it is taken on trust: the motive is type-checked with its hole standing
// for a term of `type`, and a context that does not yield the goal is refused.
// A mistaken choice of occurrences can therefore only fail to prove something.
//
// Symmetry needs no rule of its own: it is this one at the context `b = -`,
// whose C[b] is `b = b`.
struct EqualityElimination {
    Type type;
    Term lhs;
    Term rhs;
    Box<Proposition> motive;
    Box<ProofTerm> equality;
    Box<ProofTerm> evidence;

    friend bool operator==(const EqualityElimination&, const EqualityElimination&) = default;
};

// A refutation of a linear integer system (see linear.hpp). Each node narrows
// the constraints standing at it; every leaf must be contradictory.
struct ArithmeticCertificate;

// Nonnegative multiples of constraints standing at this point, by their
// position among them, whose sum has no variable left and a positive constant.
// No integer assignment satisfies them all.
struct FarkasSum {
    std::vector<std::pair<std::uint32_t, Wide>> multipliers;

    friend bool operator==(const FarkasSum&, const FarkasSum&) = default;
};

// Every integer assignment makes an integer linear form at most zero or at
// least one, so both are examined and nothing is assumed.
struct IntegerSplit {
    std::vector<std::pair<std::uint32_t, std::int64_t>> terms;
    std::int64_t constant = 0;
    Box<ArithmeticCertificate> at_most_zero;
    Box<ArithmeticCertificate> at_least_one;

    friend bool operator==(const IntegerSplit&, const IntegerSplit&) = default;
};

// One of the two members of a disjunction of the system holds; both cases are
// examined.
struct DisjunctionCases {
    std::uint32_t disjunction = 0;
    Box<ArithmeticCertificate> first;
    Box<ArithmeticCertificate> second;

    friend bool operator==(const DisjunctionCases&, const DisjunctionCases&) = default;
};

struct ArithmeticCertificate {
    std::variant<FarkasSum, IntegerSplit, DisjunctionCases> node;

    friend bool operator==(const ArithmeticCertificate&, const ArithmeticCertificate&) = default;
};

// A fact an arithmetic step reasons from: a proposition restated together with
// the evidence for it, which the kernel checks like any other.
struct ArithmeticFact {
    Proposition proposition;
    Box<ProofTerm> evidence;

    friend bool operator==(const ArithmeticFact&, const ArithmeticFact&) = default;
};

// Linear arithmetic over machine integers (SPEC.md 7.5).
//
//     p1 : F1  ...  pn : Fn      certificate refutes  F1 /\ ... /\ Fn /\ not G
//     -------------------------------------------------------------------------
//                                    G
//
// The kernel checks every fact's evidence, translates the facts and the
// negated goal into integer linear constraints itself, and checks that the
// certificate refutes them. Nothing about the translation is supplied by the
// producer, and a certificate that does not refute the system is refused.
//
// `G` is an equality or comparison, or `False`. The negation of `False` holds
// outright and states no constraint, so concluding `False` means refuting the
// facts alone: that the facts are contradictory, never merely that some goal
// follows from them.
struct LinearArithmetic {
    std::vector<ArithmeticFact> facts;
    ArithmeticCertificate certificate;

    friend bool operator==(const LinearArithmetic&, const LinearArithmetic&) = default;
};

// Both premises are derived from the condition, never supplied by the producer.
struct ConditionalElimination {
    Type type;
    Term condition;
    Term when_true;
    Term when_false;
    Box<Proposition> motive;
    Box<ProofTerm> true_case;
    Box<ProofTerm> false_case;

    friend bool operator==(const ConditionalElimination&, const ConditionalElimination&) = default;
};

// Row `row` of the float lemma table at `types` (RFC 0030, KERNEL.md 11). The
// row is a closed proposition, each proven by the FloatOps.v theorem it
// transcribes (formal/rocq/FloatFacts.v, `float_row_sound`); the goal must be
// exactly it, and is instantiated with the eliminations like any other fact.
struct FloatFact {
    std::uint32_t row = 0;
    std::vector<Type> types;

    friend bool operator==(const FloatFact&, const FloatFact&) = default;
};

// Row `row` of the integer lemma table at `types` (RFC 0033, KERNEL.md 11).
// Each row is a closed proposition about a signed machine type's truncated
// quotient and the representability of a product, proven in
// formal/rocq/IntFacts.v (`int_row_sound`); the goal must be exactly it.
struct IntFact {
    std::uint32_t row = 0;
    std::vector<Type> types;

    friend bool operator==(const IntFact&, const IntFact&) = default;
};

struct ProofTerm {
    std::variant<Reflexivity, ForallIntroduction, ForallElimination, Hypothesis, ImplicationIntroduction,
                 ImplicationElimination, EqualityElimination, ConditionalElimination, LinearArithmetic,
                 ConjunctionIntroduction, ConjunctionElimination, DisjunctionIntroduction, DisjunctionElimination,
                 FalsityElimination, UnsignedInduction, ExistentialIntroduction, ExistentialElimination, FloatFact,
                 IntFact>
        node;

    static ProofTerm float_fact(std::uint32_t row, std::vector<Type> types) {
        return ProofTerm{FloatFact{row, std::move(types)}};
    }

    static ProofTerm int_fact(std::uint32_t row, std::vector<Type> types) {
        return ProofTerm{IntFact{row, std::move(types)}};
    }

    static ProofTerm reflexivity() {
        return ProofTerm{Reflexivity{}};
    }

    static ProofTerm linear_arithmetic(std::vector<ArithmeticFact> facts, ArithmeticCertificate certificate) {
        return ProofTerm{LinearArithmetic{std::move(facts), std::move(certificate)}};
    }

    static ProofTerm conditional_elimination(Type type, Term condition, Term when_true, Term when_false,
                                             Proposition motive, ProofTerm true_case, ProofTerm false_case) {
        return ProofTerm{ConditionalElimination{std::move(type), std::move(condition), std::move(when_true),
                                                std::move(when_false), Box<Proposition>{std::move(motive)},
                                                Box<ProofTerm>{std::move(true_case)},
                                                Box<ProofTerm>{std::move(false_case)}}};
    }

    static ProofTerm hypothesis(HypothesisIndex index) {
        return ProofTerm{Hypothesis{index}};
    }

    static ProofTerm implication_introduction(Proposition premise, ProofTerm body) {
        return ProofTerm{
            ImplicationIntroduction{Box<Proposition>{std::move(premise)}, Box<ProofTerm>{std::move(body)}}};
    }

    static ProofTerm implication_elimination(Proposition implication, ProofTerm evidence, ProofTerm premise) {
        return ProofTerm{ImplicationElimination{Box<Proposition>{std::move(implication)},
                                                Box<ProofTerm>{std::move(evidence)},
                                                Box<ProofTerm>{std::move(premise)}}};
    }

    static ProofTerm equality_elimination(Type type, Term lhs, Term rhs, Proposition motive, ProofTerm equality,
                                          ProofTerm evidence) {
        return ProofTerm{EqualityElimination{std::move(type), std::move(lhs), std::move(rhs),
                                             Box<Proposition>{std::move(motive)}, Box<ProofTerm>{std::move(equality)},
                                             Box<ProofTerm>{std::move(evidence)}}};
    }

    static ProofTerm forall_introduction(Type binder, ProofTerm body) {
        return ProofTerm{ForallIntroduction{std::move(binder), Box<ProofTerm>{std::move(body)}}};
    }

    static ProofTerm conjunction_introduction(ProofTerm left, ProofTerm right) {
        return ProofTerm{ConjunctionIntroduction{Box<ProofTerm>{std::move(left)}, Box<ProofTerm>{std::move(right)}}};
    }

    static ProofTerm conjunction_elimination(Proposition conjunction, ProofTerm evidence, bool right) {
        return ProofTerm{ConjunctionElimination{Box<Proposition>{std::move(conjunction)},
                                                Box<ProofTerm>{std::move(evidence)}, right}};
    }

    static ProofTerm disjunction_introduction(ProofTerm evidence, bool right) {
        return ProofTerm{DisjunctionIntroduction{Box<ProofTerm>{std::move(evidence)}, right}};
    }

    static ProofTerm disjunction_elimination(Proposition disjunction, ProofTerm evidence, ProofTerm left_case,
                                             ProofTerm right_case) {
        return ProofTerm{
            DisjunctionElimination{Box<Proposition>{std::move(disjunction)}, Box<ProofTerm>{std::move(evidence)},
                                   Box<ProofTerm>{std::move(left_case)}, Box<ProofTerm>{std::move(right_case)}}};
    }

    static ProofTerm falsity_elimination(ProofTerm evidence) {
        return ProofTerm{FalsityElimination{Box<ProofTerm>{std::move(evidence)}}};
    }

    static ProofTerm forall_elimination(Proposition quantified, ProofTerm evidence, Term argument) {
        return ProofTerm{ForallElimination{Box<Proposition>{std::move(quantified)}, Box<ProofTerm>{std::move(evidence)},
                                           std::move(argument)}};
    }

    static ProofTerm unsigned_induction(Type binder, ProofTerm base, ProofTerm step) {
        return ProofTerm{
            UnsignedInduction{std::move(binder), Box<ProofTerm>{std::move(base)}, Box<ProofTerm>{std::move(step)}}};
    }

    static ProofTerm existential_introduction(Type binder, Term witness, Proposition body, ProofTerm evidence) {
        return ProofTerm{ExistentialIntroduction{std::move(binder), std::move(witness),
                                                 Box<Proposition>{std::move(body)},
                                                 Box<ProofTerm>{std::move(evidence)}}};
    }

    static ProofTerm existential_elimination(Proposition existential, ProofTerm evidence, ProofTerm consequence) {
        return ProofTerm{ExistentialElimination{Box<Proposition>{std::move(existential)},
                                                Box<ProofTerm>{std::move(evidence)},
                                                Box<ProofTerm>{std::move(consequence)}}};
    }

    friend bool operator==(const ProofTerm&, const ProofTerm&) = default;
};

// A proof constructor is part of the logical TCB: the checker, the describer
// and every test that enumerates the rules must account for each alternative
// (TRUST.md TCB-CORE-003). Adding one must fail here first; update the count
// only together with check_under in check.cpp, describe in proof.cpp, the rule
// lists in STATUS.md and TRUST.md, and tests/kernel/proof_fuzz_test.cpp.
static_assert(std::variant_size_v<decltype(ProofTerm::node)> == 19,
              "a kernel proof constructor was added or removed: review check_under in check.cpp, describe in "
              "proof.cpp, the rule lists in STATUS.md and TRUST.md, and tests/kernel/proof_fuzz_test.cpp");

// Recover the induction motive from the body of the quantified goal. For a
// finite unsigned binder the body itself is the motive. For @N, follow only
// leading universal binders and implication conclusions, remove the exact
// nonnegative guard for this binder at its shifted de Bruijn index, and
// preserve every other binder and premise. A missing guard is a refusal.
// The result owns the reconstructed proposition; no evidence supplies it.
[[nodiscard]] std::optional<Proposition> induction_motive(const IntType& binder, const Proposition& body);

// The kernel derives both premises from the recovered motive. The caller must
// first obtain that motive from induction_motive, never from untrusted evidence.
// Base: P(0). Step: forall n. range(n) -> P(n) -> P(n+1), with range(n)
// n < max for machine unsigned, and 0 <= n for mathematical naturals.
[[nodiscard]] Proposition induction_base(const IntType& binder, const Proposition& body);
[[nodiscard]] Proposition induction_step(const IntType& binder, const Proposition& body);

// The premise existential elimination owes for the existential `exists x : T.
// P(x)` and the goal `goal`, both stated at the same depth:
//
//     forall x : T. P(x) -> goal
//
// with `goal` lifted past the new binder, so it cannot name the witness. The
// checker derives it with this function, and a producer states it with the same
// one.
[[nodiscard]] Proposition existential_premise(const Exists& existential, const Proposition& goal);

std::string describe(const ProofTerm& proof);

} // namespace cppl::kernel
