#include "arithmetic_prover.hpp"
#include "boolean_cases.hpp"
#include "converted_booleans.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/conversion.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/math_domain.hpp"
#include "decided_cases.hpp"
#include "evidence_size.hpp"
#include "nonlinear.hpp"
#include "premise_matching.hpp"
#include "quotients.hpp"
#include "scope.hpp"
#include "selections.hpp"
#include "witnesses.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation::detail {

namespace {

// Whether `scope[index]` was reached through an implication. A side of a
// written conjunction is not: its premise is already taken apart where it is.
bool through_implication(const Scope& scope, std::size_t index) {
    for (; scope[index].from != InScope::kStated; index = scope[index].from) {
        if (scope[index].premise != InScope::kStated) {
            return true;
        }
    }
    return false;
}

// Whether `proposition`, or a side of it as a conjunction, is a disjunction.
bool states_disjunction(const k::Proposition& proposition) {
    const auto* conjunction = std::get_if<k::And>(&proposition.node);
    return conjunction != nullptr ? states_disjunction(*conjunction->left) || states_disjunction(*conjunction->right)
                                  : std::holds_alternative<k::Or>(proposition.node);
}

} // namespace

// A structured conclusion of an implication can be eliminated exactly
// like a written premise. Expose it by a checked cut so the ordinary
// existential/case mechanisms need no second notion of scope.
std::optional<k::ProofTerm> Prover::by_derived_structure(const k::Proposition& goal) {
    if (quantified_open_ >= 2 || quantified_attempts_ >= 32)
        return std::nullopt;
    const ScopeFound found = scope();
    const auto direct = premises_in_scope();
    for (std::size_t i = 0; i < found.available->size(); ++i) {
        if (quantified_attempts_ >= 32)
            break;
        const auto& entry = (*found.available)[i];
        const auto& proposition = entry.proposition;
        if (!through_implication(*found.available, i) || std::ranges::contains(direct, proposition) ||
            (!std::holds_alternative<k::Exists>(proposition.node) && !std::holds_alternative<k::Or>(proposition.node)))
            continue;
        auto evidence = bounded_evidence_of(*found.available, i);
        if (!evidence)
            continue;
        ++quantified_attempts_;
        ++quantified_open_;
        auto body = under_premise(proposition, [&] { return prove(goal); }, true);
        --quantified_open_;
        if (body)
            return k::ProofTerm::implication_elimination(k::Proposition::implication(proposition, goal),
                                                         std::move(*body), std::move(*evidence));
    }
    return std::nullopt;
}

// Instantiate a quantified premise with terms already named by the goal
// or in scope. This is especially important for an induction hypothesis
// of the form forall index. P(predecessor, index), and for universally
// quantified refinements. Every candidate argument is type-checked by
// witness_candidates; the proof contains the forall elimination itself.
// The global per-search bound also applies beneath implication/case splits.
std::optional<k::ProofTerm> Prover::by_quantified_premise(const k::Proposition& goal) {
    constexpr std::size_t max_attempts = 32;
    constexpr std::size_t max_open = 2;
    if (quantified_attempts_ >= max_attempts || quantified_open_ >= max_open || premises_.empty()) {
        return std::nullopt;
    }
    const ScopeFound found = scope();
    const Scope& available = *found.available;
    const auto stated = premises_in_scope();
    // An instance that states the goal itself is looked for first and gives
    // its attempts back, so cuts on the sides before it do not use them up.
    for (const bool exact : {true, false}) {
        const auto spent = quantified_attempts_;
        for (std::size_t i = 0; i < available.size() && quantified_attempts_ < max_attempts; ++i) {
            const auto& proposition = available[i].proposition;
            if (!std::holds_alternative<k::Forall>(proposition.node)) {
                continue;
            }
            auto evidence = bounded_evidence_of(available, i);
            if (!evidence)
                continue;
            if (auto proof = specialize(goal, proposition, *evidence, stated, 0, exact))
                return proof;
        }
        if (exact)
            quantified_attempts_ = spent;
    }
    return std::nullopt;
}

std::optional<k::ProofTerm> Prover::specialize(const k::Proposition& goal, const k::Proposition& proposition,
                                               const k::ProofTerm& evidence, const std::vector<k::Proposition>& stated,
                                               unsigned depth, bool exact) {
    constexpr unsigned max_depth = 12;
    constexpr std::size_t max_attempts = 32;
    if (proposition == goal) {
        return evidence;
    }
    if (depth >= max_depth || quantified_attempts_ >= max_attempts) {
        return std::nullopt;
    }
    if (const auto* universal = std::get_if<k::Forall>(&proposition.node)) {
        // Reuse the existing typed witness candidate collector. The
        // artificial existential is never submitted as a proposition or
        // introduced as a premise; it only describes the requested type
        // and the goal's free terms under one additional binder.
        const k::Exists candidates{universal->binder, k::Box<k::Proposition>{k::shift(goal, 1)}};
        auto arguments = premise_matching::candidates(context_, binders_, proposition, goal, stated);
        for (auto& fallback : witness_candidates(context_, binders_, candidates, stated)) {
            if (!std::ranges::contains(arguments, fallback))
                arguments.push_back(std::move(fallback));
        }
        for (const auto& argument : arguments) {
            if (quantified_attempts_ >= max_attempts) {
                break;
            }
            ++quantified_attempts_;
            if (!can_instantiate(*universal->body, argument))
                continue;
            const auto instance = k::instantiate(*universal->body, argument);
            const auto used = k::ProofTerm::forall_elimination(proposition, evidence, argument);
            if (auto proof = specialize(goal, instance, used, stated, depth + 1, exact)) {
                return proof;
            }
        }
        return std::nullopt;
    }
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        // EQ-007, FORALL-001. A pointwise equivalence supplies both
        // directions together. Keep the instance in scope while splitting
        // the two Boolean terms, including in the all-false case.
        if (const auto* eq = std::get_if<k::Eq>(&goal.node);
            eq && eq->type == k::Type{k::kBoolean} && std::holds_alternative<k::Implies>(conjunction->left->node) &&
            std::holds_alternative<k::Implies>(conjunction->right->node)) {
            const auto left = k::predicate(eq->lhs, true);
            const auto right = k::predicate(eq->rhs, true);
            const auto forward = k::Proposition::implication(left, right);
            const auto backward = k::Proposition::implication(right, left);
            if ((*conjunction->left == forward && *conjunction->right == backward) ||
                (*conjunction->left == backward && *conjunction->right == forward)) {
                const auto leaf = [&] {
                    return by_arithmetic_alone(goal, *facts());
                };
                const auto split = [&] {
                    return branches(goal, eq->rhs, leaf, leaf);
                };
                auto body = under_premise(proposition, [&] { return branches(goal, eq->lhs, split, split); });
                if (body)
                    return k::ProofTerm::implication_elimination(k::Proposition::implication(proposition, goal),
                                                                 std::move(*body), evidence);
            }
        }
        for (const bool right : {false, true}) {
            const auto& side = right ? *conjunction->right : *conjunction->left;
            auto used = k::ProofTerm::conjunction_elimination(proposition, evidence, right);
            if (auto proof = specialize(goal, side, used, stated, depth + 1, exact)) {
                return proof;
            }
        }
    } else if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        auto premise = by_assumption(*implication->premise);
        if (!premise) {
            premise = by_arithmetic_alone(*implication->premise, *facts());
        }
        // Refinement and collection guards are often conjunctions or
        // quantified propositions, not linear arithmetic leaves. Prove
        // the entire guard with the ordinary scoped search. Limit nested
        // specialization and charge it against the same global budget.
        if (!premise && !exact && quantified_open_ < 2 && quantified_attempts_ < max_attempts) {
            ++quantified_open_;
            ++quantified_attempts_;
            premise = prove(*implication->premise);
            --quantified_open_;
        }
        if (premise) {
            auto used = k::ProofTerm::implication_elimination(proposition, evidence, std::move(*premise));
            if (auto proof = specialize(goal, *implication->conclusion, used, stated, depth + 1, exact)) {
                return proof;
            }
        }
    }
    if (std::holds_alternative<k::Falsity>(proposition.node)) {
        return k::ProofTerm::falsity_elimination(evidence);
    }
    // An instantiated existential may expose the finite-support witness;
    // a disjunction may establish a domain case. They are as legitimate
    // as an equality, but are admitted only through the same checked cut.
    const bool useful = std::holds_alternative<k::Eq>(proposition.node) ||
                        std::holds_alternative<k::Exists>(proposition.node) ||
                        std::holds_alternative<k::Or>(proposition.node);
    if (exact || !useful || quantified_open_ >= 2 || quantified_attempts_ >= max_attempts ||
        by_assumption(proposition)) {
        return std::nullopt;
    }
    ++quantified_attempts_;
    // A useful instance may not be the whole goal. Introduce it by a cut
    // and prove the remaining goal under that precise proposition. The
    // hypothesis is scoped only to the cut; it is not added to the
    // context's trusted definitions or to future independent searches.
    ++quantified_open_;
    auto body = under_premise(proposition, [&] { return prove(goal); });
    --quantified_open_;
    if (body) {
        return k::ProofTerm::implication_elimination(k::Proposition::implication(proposition, goal), std::move(*body),
                                                     evidence);
    }
    return std::nullopt;
}

// SPEC: ARITH-006, PROOF-002. One decidable order split, without a
// recursive search. The unsuccessful side of the comparison must
// yield a checked contradiction before cancellation can be concluded.
std::optional<k::ProofTerm> Prover::by_product_order(const k::Proposition& goal) {
    std::optional<k::Term> hint;
    auto direct = nonlinear_evidence(refuter_, binders_, *facts(), goal, &hint);
    if (direct || !hint || product_splits_ >= 6 || by_arithmetic(k::predicate(*hint, true)) ||
        by_arithmetic(k::predicate(*hint, false))) {
        return direct;
    }
    ++product_splits_;
    const auto arm = [&] {
        if (auto linear = by_arithmetic(goal)) {
            return linear;
        }
        return nonlinear_evidence(refuter_, binders_, *facts(), goal);
    };
    return branches(goal, *hint, arm, arm);
}

// Sign-sensitive bounds for signed multiplication need not be expressible
// by a single narrowed machine type, and the order of two quotients of one
// dividend holds by the dividend's sign. Split on the sign of a factor, or of
// such a dividend, only when neither outcome is already established. Both cases
// are checked using ordinary conditional elimination, never by assuming a sign
// globally.
std::optional<k::ProofTerm> Prover::by_product_sign(const k::Proposition& goal) {
    constexpr std::size_t max_splits = 6;
    constexpr std::size_t max_open = 2;
    if (product_splits_ >= max_splits || product_open_ >= max_open) {
        return std::nullopt;
    }
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr || equality->type != k::Type{k::kBoolean}) {
        return std::nullopt;
    }
    const auto* product = std::get_if<k::Prim>(&equality->lhs.node);
    const auto* expected = std::get_if<k::Literal>(&equality->rhs.node);
    if (product == nullptr || expected == nullptr || expected->value != 1) {
        return std::nullopt;
    }
    std::vector<std::pair<k::IntType, k::Term>> operands;
    const auto factors = [&](const k::Prim& operation) {
        if (operation.arguments.size() != 2 || !k::is_machine(operation.type) ||
            operation.type.signedness != k::Signedness::Signed) {
            return;
        }
        for (const k::Term& factor : operation.arguments) {
            if (!std::holds_alternative<k::Literal>(factor.node)) {
                operands.emplace_back(operation.type, factor);
            }
        }
    };
    if (product->op == k::PrimOp::MulFits) {
        factors(*product);
    } else if (k::is_comparison(product->op)) {
        // SPEC: ARITH-006. Each corner product can fit even when translating
        // a whole interval across zero to start at zero would overflow.
        // Prove the comparison in each half with its own tighter bounds.
        for (const auto& operand : product->arguments) {
            const auto* term = std::get_if<k::Prim>(&operand.node);
            if (term && term->op == k::PrimOp::MulWrap) {
                factors(*term);
            }
        }
    }
    for (auto& dividend : quotient_dividends(context_, goal)) {
        operands.push_back(std::move(dividend));
    }
    for (const auto& [type, operand] : operands) {
        if (product_splits_ >= max_splits) {
            break;
        }
        const auto zero = k::Term::literal(type, 0);
        const auto condition = k::Term::primitive(k::PrimOp::LessEqual, type, {zero, operand});
        const auto positive = k::predicate(condition, true);
        const auto negative = k::predicate(condition, false);
        if (by_assumption(positive) || by_assumption(negative) || by_arithmetic(positive) || by_arithmetic(negative)) {
            continue;
        }
        ++product_splits_;
        ++product_open_;
        auto when_positive = under_premise(positive, [&] { return prove(goal); });
        auto when_negative = when_positive ? under_premise(negative, [&] { return prove(goal); }) : std::nullopt;
        --product_open_;
        if (when_positive && when_negative) {
            return k::ProofTerm::conditional_elimination(
                k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1), k::Term::literal(k::kBoolean, 0),
                k::shift(goal, 1), std::move(*when_positive), std::move(*when_negative));
        }
    }
    return std::nullopt;
}

// What is in scope that arithmetic reads: its equality leaves.
std::shared_ptr<const std::vector<k::ArithmeticFact>> Prover::facts() const {
    return scope().facts;
}

// `in_scope` and its equality leaves for the premises now in scope, found
// once while they and the binders stay as they are. Premises are pushed
// and popped as a stack, so the stamp of the last one names all of them.
const ScopeFound& Prover::scope() const {
    const std::uint64_t stamp = premises_.empty() ? 0 : premises_.back().stamp;
    if (scope_.available == nullptr || scope_.stamp != stamp || scope_.binders != binders_.size()) {
        auto available = std::make_shared<const Scope>(in_scope());
        std::size_t nodes = 0;
        for (const InScope& entry : *available) {
            nodes += proposition_size(entry.proposition, kMaxSearchedNodes);
        }
        refuter_.charge(nodes);
        auto known = facts_of(*available);
        for (auto& converted : converted_boolean_facts(refuter_, binders_, known))
            known.push_back(std::move(converted));
        scope_ = ScopeFound{stamp, binders_.size(), available,
                            std::make_shared<const std::vector<k::ArithmeticFact>>(std::move(known))};
    }
    return scope_;
}

// SPEC: ARITH-015, EQ-007. A checked call may state its flag as an
// equality with a pure test. Expose that test before taking cases, even
// when C++ promoted both booleans. Nothing about the flag is assumed.
std::optional<k::ProofTerm> Prover::by_overflow_premise(const k::Proposition& goal) {
    constexpr std::size_t max_expansions = 8;
    if (overflow_expansions_ >= max_expansions)
        return std::nullopt;
    const auto test = [](const k::Term& side) {
        const k::Term* term = &side;
        while (const auto* op = std::get_if<k::Prim>(&term->node)) {
            if (k::is_representability(op->op))
                return true;
            if ((op->op != k::PrimOp::Not && op->op != k::PrimOp::Convert) || op->arguments.size() != 1)
                return false;
            term = &op->arguments.front();
        }
        return false;
    };
    const auto known = facts();
    for (const auto& fact : *known) {
        const auto* eq = std::get_if<k::Eq>(&fact.proposition.node);
        if (!eq || !eq->type.is_integer())
            continue;
        auto exposed = normalized_definition(context_, *eq);
        if (!exposed || std::ranges::contains(*known, *exposed, &k::ArithmeticFact::proposition))
            continue;
        const auto& normalized = std::get<k::Eq>(exposed->node);
        if (!test(normalized.lhs) && !test(normalized.rhs))
            continue;
        ++overflow_expansions_;
        auto body = under_premise(*exposed, [&] { return prove(goal); });
        if (body) {
            auto evidence = obligations::convert_equality(*eq, normalized, *fact.evidence);
            return k::ProofTerm::implication_elimination(k::Proposition::implication(std::move(*exposed), goal),
                                                         std::move(*body), std::move(evidence));
        }
        if (overflow_expansions_ >= max_expansions || refuter_.given_up())
            break;
    }
    return std::nullopt;
}

// The premises in scope, restated at the leaf, each with its hypothesis,
// and the conclusion of every implication among them whose premise is
// available exactly as stated (scope.hpp): a postcondition relating a
// Boolean result to a proposition, with the path's fact about that result
// (SPEC.md RUNTIMECHECK-006, RUNTIMECHECK-011).
Scope Prover::in_scope() const {
    return scope_of(premises_in_scope());
}

// A fact in scope that a goal about to be split into its conjuncts would
// otherwise reach in each of them through `kRestatedEliminations` or more
// eliminations, each copying what it eliminates from. Restated as a premise
// by a cut, it is reached by its hypothesis instead, and the chain is in the
// proof once. The kernel checks the cut like any other step.
std::optional<k::ArithmeticFact> Prover::restating() const {
    const auto known = facts();
    for (const auto& fact : *known) {
        if (eliminations(*fact.evidence) >= kRestatedEliminations) {
            return fact;
        }
    }
    return std::nullopt;
}

// The disjunctions a premise states, itself or as a side of a conjunction,
// each with the evidence conjunction elimination reaches it by: a
// postcondition `r <= a && r <= b && (r == a || r == b)` is supposed whole,
// and its disjunction is still a case analysis to take.
void Prover::disjunctions_of(const k::Proposition& proposition, k::ProofTerm evidence,
                             std::vector<std::pair<k::Proposition, k::ProofTerm>>& found) {
    if (std::holds_alternative<k::Or>(proposition.node)) {
        found.emplace_back(proposition, std::move(evidence));
    } else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        disjunctions_of(*conjunction->left, k::ProofTerm::conjunction_elimination(proposition, evidence, false), found);
        disjunctions_of(*conjunction->right,
                        k::ProofTerm::conjunction_elimination(proposition, std::move(evidence), true), found);
    }
}

// Evidence for `goal` by taking cases on a disjunction a premise in scope
// states. The goal is established under each side separately; nothing
// here learns which side holds, and the kernel checks each case against
// its own side.
std::optional<k::ProofTerm> Prover::by_premise_cases(const k::Proposition& goal) {
    for (std::size_t index = premises_.size(); index > 0; --index) {
        if (!states_disjunction(premises_[index - 1].proposition)) {
            continue;
        }
        const auto shifted = k::shift(premises_[index - 1].proposition,
                                      static_cast<std::uint32_t>(binders_.size() - premises_[index - 1].binders));
        std::vector<std::pair<k::Proposition, k::ProofTerm>> found;
        disjunctions_of(
            shifted, k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - index)}),
            found);
        for (std::size_t position = 0; position < found.size(); ++position) {
            if (std::ranges::contains(premises_[index - 1].opened, position)) {
                continue;
            }
            if (++splits_.cases > kMaxCaseSplits) {
                return std::nullopt;
            }
            const auto& disjunction = std::get<k::Or>(found[position].first.node);
            // The disjunction is used up by this analysis. Its premise's
            // hypothesis stays in place, so the indices of the premises
            // around it do not move, but the search does not open it again.
            premises_[index - 1].opened.push_back(position);
            auto left = under_premise(*disjunction.left, [&] { return prove(goal); });
            std::optional<k::ProofTerm> right;
            if (left) {
                right = under_premise(*disjunction.right, [&] { return prove(goal); });
            }
            premises_[index - 1].opened.pop_back();
            if (!left || !right) {
                continue;
            }
            return k::ProofTerm::disjunction_elimination(found[position].first, found[position].second,
                                                         std::move(*left), std::move(*right));
        }
    }
    return std::nullopt;
}

// CXXTYPE-015, EXISTS-003. The finite-table strategy supplies a bound
// or a missing key. Opening its premise for unrelated goals spends the
// same elimination budget needed to use an actual existential premise.
// In particular, x != y is a negative test but not a membership lookup.
static bool support_goal(const k::Exists& goal) {
    if (goal.binder != k::Type{k::kMathInteger})
        return false;
    const auto* both = std::get_if<k::And>(&goal.body->node);
    const auto& claim = both ? *both->right : *goal.body;
    if (std::holds_alternative<k::Forall>(claim.node))
        return true;
    const auto* test = std::get_if<k::Eq>(&claim.node);
    return test && std::holds_alternative<k::Element>(test->lhs.node) && claim == k::predicate(test->lhs, false);
}

// A witness is scoped by the kernel's existential elimination. Search
// alternative premises after a failed opening, but bound the total number
// of attempts and the number of simultaneously open witnesses.
std::optional<std::optional<k::ProofTerm>> Prover::by_premise_witness(const k::Proposition& goal) {
    constexpr std::size_t max_attempts = 32;
    constexpr std::size_t max_open = 8;
    if (existential_open_ >= max_open || existential_attempts_ >= max_attempts) {
        return std::nullopt;
    }
    for (std::size_t index = premises_.size(); index > 0; --index) {
        if (!states_existential(premises_[index - 1].proposition)) {
            continue;
        }
        const auto shifted = k::shift(premises_[index - 1].proposition,
                                      static_cast<std::uint32_t>(binders_.size() - premises_[index - 1].binders));
        std::vector<std::pair<k::Proposition, k::ProofTerm>> found;
        existentials_of(
            shifted, k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - index)}),
            found);
        for (std::size_t position = 0; position < found.size(); ++position) {
            if (std::ranges::contains(premises_[index - 1].witnessed, position)) {
                continue;
            }
            const auto& existential = std::get<k::Exists>(found[position].first.node);
            const auto* carrier = std::get_if<k::ValueType>(&existential.binder.node);
            const auto* wanted = std::get_if<k::Exists>(&goal.node);
            const bool support = observations_ && carrier && carrier->identity == source::kMathFiniteSupport &&
                                 wanted && support_goal(*wanted);
            const bool listing = wanted && carrier &&
                                 source::math_domain(carrier->identity) == source::MathDomain::Sequence &&
                                 wanted->binder == existential.binder;
            if (observations_ && !existential.binder.is_integer() && !support && !listing)
                continue;
            if (existential_attempts_ >= max_attempts)
                return std::nullopt;
            ++existential_attempts_;
            ++existential_open_;
            premises_[index - 1].witnessed.push_back(position);
            binders_.push_back(existential.binder);
            const auto spent = splits_;
            auto inner = under_premise(*existential.body, [&] {
                const auto next = k::shift(goal, 1);
                // EXISTS-003/004. Reuse an opened witness at the new
                // binder depth. Prove the entire new body, including all
                // type predicates and definedness conditions.
                if (listing) {
                    const auto& target = std::get<k::Exists>(next.node);
                    const auto witness = k::Term::variable(k::VarIndex{0});
                    if (++witness_attempts_ <= kMaxWitnessAttempts && can_instantiate(*target.body, witness)) {
                        if (auto body = prove(k::instantiate(*target.body, witness)))
                            return std::optional{k::ProofTerm::existential_introduction(
                                target.binder, witness, *target.body, std::move(*body))};
                    }
                }
                return support ? by_finite_support(next) : prove(next);
            });
            binders_.pop_back();
            premises_[index - 1].witnessed.pop_back();
            --existential_open_;
            if (!inner) {
                splits_ = spent;
                continue;
            }
            return k::ProofTerm::existential_elimination(
                found[position].first, found[position].second,
                k::ProofTerm::forall_introduction(existential.binder, std::move(*inner)));
        }
    }
    return std::nullopt;
}

// Use the canonical scope closure, including checked implication
// elimination, for quantified, existential and disjunctive facts too.
std::optional<k::ProofTerm> Prover::by_assumption(const k::Proposition& goal) const {
    const auto available = scope().available;
    if (auto direct = proof_in_scope(*available, goal))
        return direct;
    if (auto contradiction = proof_in_scope(*available, k::Proposition::falsity()))
        return k::ProofTerm::falsity_elimination(std::move(*contradiction));
    return std::nullopt;
}

// The premises in scope, each stated under the binders opened since.
std::vector<k::Proposition> Prover::premises_in_scope() const {
    std::vector<k::Proposition> stated;
    stated.reserve(premises_.size());
    for (const Premise& premise : premises_) {
        stated.push_back(k::shift(premise.proposition, static_cast<std::uint32_t>(binders_.size() - premise.binders)));
    }
    return stated;
}

// SPEC: EXISTS-003, CXXTYPE-012. Two existential alternatives may
// require opposite orders of the same endpoints. Decide the natural
// guard on a candidate and prove both bodies with concrete witnesses.
std::optional<k::ProofTerm> Prover::by_alternative_witness(const k::Proposition& goal) {
    const auto& either = std::get<k::Or>(goal.node);
    const auto* left = std::get_if<k::Exists>(&either.left->node);
    const auto* right = std::get_if<k::Exists>(&either.right->node);
    constexpr auto z = k::kMathInteger;
    if (!left || !right || left->binder != k::Type{z} || right->binder != left->binder ||
        splits_.cases >= kMaxCaseSplits || witness_attempts_ >= kMaxWitnessAttempts)
        return std::nullopt;
    const auto guard = [](const k::Term& x) {
        return k::Term::primitive(k::PrimOp::LessEqual, k::kMathInteger, {k::Term::literal(k::kMathInteger, 0), x});
    };
    const auto natural = k::predicate(guard(k::Term::variable(k::VarIndex{0})), true);
    for (const auto* side : {left, right}) {
        const auto* body = std::get_if<k::And>(&side->body->node);
        if (!body || *body->left != natural || !std::holds_alternative<k::Eq>(body->right->node))
            return std::nullopt;
    }
    const auto introduce = [&](const k::Exists& side, const k::Term& term, bool second) -> std::optional<k::ProofTerm> {
        if (++witness_attempts_ > kMaxWitnessAttempts || !can_instantiate(*side.body, term))
            return std::nullopt;
        auto proof = discharged(k::instantiate(*side.body, term));
        if (!proof)
            return std::nullopt;
        return k::ProofTerm::disjunction_introduction(
            k::ProofTerm::existential_introduction(side.binder, term, *side.body, std::move(*proof)), second);
    };
    const auto alternatives = witness_candidates(context_, binders_, *right, {});
    for (const auto& candidate : witness_candidates(context_, binders_, *left, {})) {
        if (++splits_.cases > kMaxCaseSplits || witness_attempts_ >= kMaxWitnessAttempts)
            break;
        const auto yes = [&] {
            return introduce(*left, candidate, false);
        };
        const auto no = [&]() -> std::optional<k::ProofTerm> {
            for (const auto& other : alternatives) {
                if (auto proof = introduce(*right, other, true))
                    return proof;
            }
            return std::nullopt;
        };
        if (auto proof = branches(goal, guard(candidate), yes, no))
            return proof;
    }
    return std::nullopt;
}

// EXISTS-003. Among k+1 consecutive candidates, at least one avoids k
// values. Split the interval and classify values only until one side
// fills. Recurse on the other side with every unclassified value still
// present. This guides the search only. Each leaf proves the entire
// original instance, including all excluded values and both bounds.
std::optional<k::ProofTerm> Prover::by_distinct_witness(const k::Exists& existential) {
    constexpr auto z = k::kMathInteger;
    if (existential.binder != k::Type{z} || proposition_size(*existential.body, 513) > 512)
        return std::nullopt;
    using Terms = std::vector<k::Term>;
    using Proof = std::optional<k::ProofTerm>;
    const auto excluded = excluded_witness_values(*existential.body);
    if (excluded.size() < 3)
        return std::nullopt;
    const auto goal = k::Proposition::exists(existential.binder, *existential.body);
    // One deterministic selector, without recursive witness search.
    // Charge interval decisions to the shared operand split budget.
    if (++witness_attempts_ > kMaxWitnessAttempts)
        return std::nullopt;
    EvidenceBudget kept{kMaxKeptEvidence};
    const auto discharge = [&](const auto& self, const k::Proposition& p) -> Proof {
        if (const auto* both = std::get_if<k::And>(&p.node)) {
            auto left = self(self, *both->left);
            auto right = left ? self(self, *both->right) : std::nullopt;
            if (!right)
                return std::nullopt;
            return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
        }
        if (const auto* neg = std::get_if<k::Implies>(&p.node);
            neg && std::holds_alternative<k::Falsity>(neg->conclusion->node))
            return under_premise(*neg->premise, [&] {
                if (*neg->premise == *neg->conclusion)
                    return by_assumption(*neg->conclusion);
                return by_arithmetic(*neg->conclusion);
            });
        return by_arithmetic(p);
    };
    const auto interval = [&](const auto& self, std::size_t start, const Terms& possible) -> Proof {
        if (refuter_.given_up())
            return std::nullopt;
        if (possible.empty()) {
            auto witness = k::Term::literal(z, start);
            if (!can_instantiate(*existential.body, witness))
                return std::nullopt;
            auto proof = discharge(discharge, k::instantiate(*existential.body, witness));
            if (!proof)
                return std::nullopt;
            auto leaf = k::ProofTerm::existential_introduction(existential.binder, witness, *existential.body,
                                                               std::move(*proof));
            if (!kept.take(evidence_size(leaf, kMaxKeptEvidence + 1)))
                return std::nullopt;
            return leaf;
        }
        const auto width = possible.size() + 1;
        const auto middle = start + width / 2;
        Terms low, high;
        const auto classify = [&](const auto& next, std::size_t i) -> Proof {
            const bool full = low.size() == width / 2;
            if (full || high.size() == width - width / 2) {
                auto keep = full ? high : low;
                for (auto j = i; j < possible.size(); ++j)
                    keep.push_back(possible[j]);
                return self(self, full ? middle : start, keep);
            }
            if (i >= possible.size() || ++operand_branches_ > kMaxOperandBranches)
                return std::nullopt;
            const auto follow = [&](Terms& side) {
                side.push_back(possible[i]);
                auto result = next(next, i + 1);
                side.pop_back();
                return result;
            };
            if (const auto* literal = std::get_if<k::Literal>(&possible[i].node))
                return follow(literal->value < middle ? low : high);
            auto test = k::Term::primitive(k::PrimOp::Less, z, {possible[i], k::Term::literal(z, middle)});
            return branches(goal, test, [&] { return follow(low); }, [&] { return follow(high); });
        };
        return classify(classify, 0);
    };
    return interval(interval, 0, excluded);
}

// Evidence for an existential goal by a concrete witness (SPEC.md
// EXISTS-003): each candidate is tried by proving the goal's body at it,
// and the first that is proven is introduced with that evidence, which the
// kernel checks whole. A witness is never assumed, and finding none proves
// nothing.
std::optional<k::ProofTerm> Prover::by_witness(const k::Exists& existential) {
    auto stated = premises_in_scope();
    if (observations_)
        std::ranges::reverse(stated);
    auto candidates = witness_candidates(context_, binders_, existential, stated, observations_ && !decided_first_);
    if (observations_) {
        // A nonempty sequence supplies an element at zero. Try that
        // value early in one pass. The bounds still have to follow.
        if (decided_first_) {
            const auto zero = k::Term::literal(k::kMathInteger, 0);
            const auto boundary = [&](const k::Term& candidate) {
                const auto* read = std::get_if<k::Element>(&candidate.node);
                return read && read->arguments.size() == 2 && read->arguments[1] == zero;
            };
            const auto first = std::ranges::find_if(candidates, boundary);
            if (first != candidates.end())
                std::rotate(candidates.begin(), first, first + 1);
        }
        // SPEC: EXISTS-003. After splitting an observed equality, try the
        // actual keys of the active arm before generic interval endpoints.
        // Reorder only candidates already checked at this binder depth.
        auto first = candidates.begin();
        for (const auto& premise : stated) {
            const auto* eq = std::get_if<k::Eq>(&premise.node);
            if (!eq || first == candidates.end())
                continue;
            for (const auto* side : {&eq->lhs, &eq->rhs}) {
                const auto* read = std::get_if<k::Element>(&side->node);
                if (!read || read->arguments.size() != 2)
                    continue;
                const auto key = std::find(first, candidates.end(), read->arguments[1]);
                if (key != candidates.end()) {
                    std::rotate(first, key, key + 1);
                    ++first;
                }
            }
        }
    }
    for (std::size_t tried = 0; tried < candidates.size(); ++tried) {
        const k::Term& witness = candidates[tried];
        if (++witness_attempts_ > kMaxWitnessAttempts) {
            const auto untried = candidates.size() - tried;
            candidates.resize(tried);
            refuter_.witnesses_tried(existential.binder, std::move(candidates), searching_, untried);
            return std::nullopt;
        }
        if (!can_instantiate(*existential.body, witness))
            continue;
        const k::Proposition instance = k::instantiate(*existential.body, witness);
        const Splits spent = splits_;
        auto proof = by_assumption(instance);
        if (!proof) {
            proof = prove(instance);
        }
        if (proof) {
            return k::ProofTerm::existential_introduction(existential.binder, witness, *existential.body,
                                                          std::move(*proof));
        }
        splits_ = spent;
    }
    auto distinct = by_distinct_witness(existential);
    if (!distinct)
        refuter_.witnesses_tried(existential.binder, std::move(candidates), searching_);
    return distinct;
}

// SPEC: EQ-007, PROOF-002. A guarded read at the other index may
// contradict the value at this one. Prove the guard before transporting
// its conclusion back. In particular, keep the bound even when the
// second index may be a past-the-end sentinel.
std::optional<k::ProofTerm> Prover::by_guarded_read(const k::Proposition& goal, const k::Term& source,
                                                    const k::Term& target, const k::ProofTerm& equality) {
    const auto found = scope();
    const auto& available = *found.available;
    std::size_t attempts = 0;
    for (std::size_t i = 0; i < available.size() && attempts < 4; ++i) {
        const auto& proposition = available[i].proposition;
        const auto* implication = std::get_if<k::Implies>(&proposition.node);
        if (!implication || proposition_size(proposition, 513) > 512)
            continue;
        const auto& conclusion = *implication->conclusion;
        Scope sides;
        offer_sides(InScope{conclusion}, sides);
        if (!std::ranges::any_of(sides, [&](const InScope& side) {
                const auto* fact = std::get_if<k::Eq>(&side.proposition.node);
                return fact && (reads_at(fact->lhs, target) || reads_at(fact->rhs, target));
            }))
            continue;
        ++attempts;
        auto replace = obligations::rewrite_context(conclusion, target);
        if (!replace || !can_instantiate(*replace, source))
            continue;
        auto premise = bounded_evidence_of(available, i);
        if (!premise)
            continue;
        auto guard = by_arithmetic_alone(*implication->premise, *found.facts);
        if (!guard)
            continue;
        auto value = k::instantiate(*replace, source);
        auto closed = under_premise(value, [&] {
            if (auto direct = by_arithmetic(goal))
                return direct;
            return by_derived_selection(goal, &source);
        });
        if (!closed)
            continue;
        auto evidence = k::ProofTerm::implication_elimination(proposition, std::move(*premise), std::move(*guard));
        auto moved = k::ProofTerm::equality_elimination(k::Type{k::kMathInteger}, source, target, std::move(*replace),
                                                        equality, std::move(evidence));
        return k::ProofTerm::implication_elimination(k::Proposition::implication(std::move(value), goal),
                                                     std::move(*closed), std::move(moved));
    }
    return std::nullopt;
}

bool Prover::reads_at(const k::Term& term, const k::Term& index) {
    if (const auto* element = std::get_if<k::Element>(&term.node))
        return element->arguments.size() == 2 && element->arguments[1] == index;
    if (const auto* op = std::get_if<k::Prim>(&term.node))
        return std::ranges::any_of(op->arguments, [&](const auto& arg) { return reads_at(arg, index); });
    return false;
}

// SPEC: EQ-007, PROOF-002. In the equal-index arm a known Boolean
// observation and its negation can refer to the same entry. Transport
// the whole predicate, including any guards on its partial reads.
std::optional<k::ProofTerm> Prover::by_opposed_reads(const k::Term& left, const k::Term& right) {
    const auto known = facts();
    std::size_t visits = 0;
    for (const auto& fact : *known) {
        if (++visits > 128)
            break;
        const auto* eq = std::get_if<k::Eq>(&fact.proposition.node);
        if (!eq || eq->type != k::Type{k::kBoolean} || proposition_size(fact.proposition, 513) > 512 ||
            !reads_at(eq->lhs, left))
            continue;
        const auto* literal = std::get_if<k::Literal>(&eq->rhs.node);
        if (!literal || literal->type != k::kBoolean)
            continue;
        auto denied =
            k::Proposition::equality(eq->type, eq->lhs, k::Term::literal(k::kBoolean, literal->value == 0 ? 1 : 0));
        auto motive = obligations::rewrite_context(denied, left);
        if (!motive || !can_instantiate(*motive, right))
            continue;
        auto opposite = by_assumption(k::instantiate(*motive, right));
        if (!opposite)
            continue;
        const auto type = k::Type{k::kMathInteger};
        auto equal = by_assumption(k::Proposition::equality(type, left, right));
        if (!equal)
            return std::nullopt;
        auto moved = k::ProofTerm::equality_elimination(type, left, right, std::move(*motive), std::move(*equal),
                                                        std::move(*opposite));
        std::vector<k::ArithmeticFact> conflict{fact, {std::move(denied), k::Box<k::ProofTerm>{std::move(moved)}}};
        if (auto contradiction = by_arithmetic(k::Proposition::falsity(), conflict))
            return k::ProofTerm::falsity_elimination(std::move(*contradiction));
    }
    return std::nullopt;
}

// Evidence for a goal about a selection, by taking cases on its condition.
// Each branch supposes the condition's own truth and states the goal with
// that branch's value in place of the selection, which is what the kernel
// derives from the motive itself. A disjunction no side of which holds
// alone is about the selection in its sides: `r == 0 || x > 0`, where `r`
// is `x > 0 ? 1 : 0`, holds by one side in each case.
std::optional<k::ProofTerm> Prover::by_conditional(const k::Proposition& goal) {
    if (auto decided = decided_first_ ? decided_case_split(goal, boolean_search(), decided_) : std::nullopt) {
        return decided;
    }
    // Let quantified collection facts match a whole index expression
    // before spending the split budget on its component choices.
    const auto selection = selection_in(goal, counting_, rewriting_ || decided_first_);
    if (!selection) {
        // SPEC: EQ-007, PROOF-002. A different disjunct may hold
        // in each branch. Transport the entire goal through a single
        // checked unfolding, then prove both branches in that context.
        if (std::holds_alternative<k::Or>(goal.node)) {
            auto endpoint = alternative_selection(context_, goal);
            if (!endpoint)
                return std::nullopt;
            auto motive = obligations::rewrite_context(goal, endpoint->lhs);
            if (!motive || !can_instantiate(*motive, endpoint->rhs))
                return std::nullopt;
            auto expanded = k::instantiate(*motive, endpoint->rhs);
            if (!selection_in(expanded, counting_))
                return std::nullopt;
            auto cases = by_conditional(expanded);
            if (!cases)
                return std::nullopt;
            return k::ProofTerm::equality_elimination(endpoint->type, std::move(endpoint->lhs),
                                                      std::move(endpoint->rhs), std::move(*motive),
                                                      k::ProofTerm::reflexivity(), std::move(*cases));
        }
        // SPEC: EQ-001, EQ-005, EQ-007. A definition can hide the selection
        // that determines this comparison. Split the exposed term only if
        // the ordinary case rule applies, then transport back to the exact
        // written endpoints. Both transports require kernel-checked refl.
        const auto* eq = std::get_if<k::Eq>(&goal.node);
        const auto normal = eq ? normalized_selection(context_, *eq) : std::nullopt;
        if (!normal || !selection_in(*normal, counting_))
            return std::nullopt;
        const auto& exposed = *normal;
        if (auto proof = by_conditional(exposed))
            return obligations::convert_equality(std::get<k::Eq>(exposed.node), *eq, std::move(*proof));
        return std::nullopt;
    }
    if (selection->count ? ++splits_.counts > kMaxCountSplits : ++splits_.cases > kMaxCaseSplits) {
        return std::nullopt;
    }
    const auto& branch = std::get<k::Prim>(selection->term.node);
    auto motive = obligations::rewrite_context(goal, selection->term);
    if (!motive) {
        return std::nullopt;
    }
    const auto arm = [&](bool taken) {
        if (selection->count) {
            counting_.push_back(*selection->count);
        }
        // A case the premises already exclude closes by their refutation.
        auto proof = under_premise(k::predicate(branch.arguments[0], taken), [&] {
            auto excluded = by_arithmetic(k::Proposition::falsity());
            if (excluded) {
                return std::optional{k::ProofTerm::falsity_elimination(std::move(*excluded))};
            }
            const auto& value = branch.arguments[taken ? 1 : 2];
            const auto child = k::instantiate(*motive, value);
            if (selection->count && std::holds_alternative<k::Literal>(value.node)) {
                if (auto closed = by_fixed_count(child, *selection->count)) {
                    return closed;
                }
            }
            return prove(child);
        });
        if (selection->count) {
            counting_.pop_back();
        }
        return proof;
    };
    auto when_true = arm(true);
    if (!when_true) {
        return std::nullopt;
    }
    auto when_false = arm(false);
    if (!when_false) {
        return std::nullopt;
    }
    return k::ProofTerm::conditional_elimination(k::Type{branch.type}, branch.arguments[0], branch.arguments[1],
                                                 branch.arguments[2], *motive, std::move(*when_true),
                                                 std::move(*when_false));
}

} // namespace cppl::automation::detail
