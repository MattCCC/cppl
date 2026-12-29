#include "arithmetic_prover.hpp"
#include "boolean_cases.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/obligation.hpp"
#include "disjunctions.hpp"
#include "evidence_size.hpp"
#include "float_bounds.hpp"
#include "float_order.hpp"
#include "float_rows.hpp"
#include "lemma_rows.hpp"
#include "nonlinear.hpp"
#include "nonlinear_detail.hpp"
#include "quotients.hpp"
#include "relevance.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <ranges>
#include <set>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation::detail {

namespace {

// The goals of one search whose floating premises are decided. A cost threshold.
constexpr std::size_t kMaxDecidedPremises = 64;

// The odd part of a coefficient under an optional offset. This only chooses
// a multiplier to try, never an equality to accept (SPEC: ARITH-003).
std::optional<k::Wide> odd_factor(const k::Term& side, const k::IntType& type, unsigned depth) {
    const auto* op = std::get_if<k::Prim>(&side.node);
    if (!op || op->type != type || op->arguments.size() != 2) {
        return std::nullopt;
    }
    for (const auto& operand : op->arguments) {
        if (op->op == k::PrimOp::MulWrap) {
            const auto* literal = std::get_if<k::Literal>(&operand.node);
            if (literal && literal->type == type && literal->value > 1 && k::is_representable(type, literal->value)) {
                // Multiplying by the inverse of the odd part leaves every
                // factor of two in the equality. Any further cancellation
                // requires a separate range proof in this width.
                auto odd = literal->value;
                while (odd % 2 == 0) {
                    odd /= 2;
                }
                if (odd > 1) {
                    return odd;
                }
            }
        } else if (depth && (op->op == k::PrimOp::AddWrap || op->op == k::PrimOp::SubWrap)) {
            if (auto factor = odd_factor(operand, type, depth - 1)) {
                return factor;
            }
        }
    }
    return std::nullopt;
}

// Multiplying both sides by the same literal is congruence, even when
// multiplication wraps. The kernel normalizes the products in the ring.
// In particular no step assumes multiplication is injective.
std::optional<k::ArithmeticFact> scaled_equality(const k::ArithmeticFact& fact) {
    const auto* eq = std::get_if<k::Eq>(&fact.proposition.node);
    if (!eq || !eq->type.is_integer()) {
        return std::nullopt;
    }
    const auto type = eq->type.integer_type();
    if (!k::is_machine(type) || type.signedness != k::Signedness::Unsigned) {
        return std::nullopt;
    }
    const auto factor = odd_factor(eq->lhs, type, 2).or_else([&] { return odd_factor(eq->rhs, type, 2); });
    if (!factor) {
        return std::nullopt;
    }
    // The product is 1 modulo 2^i. Adding bit i to the multiplier
    // toggles that bit of the product and leaves all lower bits alone.
    // Both factors fit 64 bits, so the product fits WideUnsigned.
    k::WideUnsigned inverse = 1;
    for (unsigned i = 1; i < type.width; ++i) {
        const auto bit = k::WideUnsigned{1} << i;
        if ((static_cast<k::WideUnsigned>(*factor) * inverse & bit) != 0) {
            inverse |= bit;
        }
    }
    const auto multiplier = literal(type, static_cast<k::Wide>(inverse));
    const auto scaled = [&](const k::Term& lhs, const k::Term& rhs) {
        return k::Proposition::equality(eq->type, times(type, multiplier, lhs), times(type, multiplier, rhs));
    };
    auto motive = scaled(variable(0), k::shift(eq->rhs, 1));
    auto proof = k::ProofTerm::equality_elimination(eq->type, eq->lhs, eq->rhs, std::move(motive), *fact.evidence,
                                                    k::ProofTerm::reflexivity());
    return k::ArithmeticFact{scaled(eq->lhs, eq->rhs), k::Box<k::ProofTerm>{std::move(proof)}};
}

std::vector<Equality> decided_values(std::vector<FloatDecision> decisions) {
    std::vector<Equality> values;
    values.reserve(decisions.size());
    for (FloatDecision& decided : decisions) {
        values.push_back(Equality{k::Type{k::kBoolean}, std::move(decided.atom), std::move(decided.value),
                                  std::move(decided.evidence)});
    }
    return values;
}

} // namespace

// A disjunctive goal by one of its sides, or by cases on them where a
// decidability principle covers the sides (disjunctions.hpp).
std::optional<k::ProofTerm> Prover::by_disjunction(const k::Proposition& goal) {
    return disjunction_evidence(
        goal, boolean_search(), [this] { return ++splits_.cases <= kMaxCaseSplits; }, decided_first_);
}

// A goal arithmetic cannot state, such as an equality of structured values,
// still follows from premises that are contradictory on their own: they are
// refuted into `False` with no goal taking part, and the goal is closed from
// that by falsity elimination.
std::optional<k::ProofTerm> Prover::by_arithmetic(const k::Proposition& goal) const {
    const auto known = facts();
    if (auto proof = by_arithmetic(goal, *known))
        return proof;
    // SPEC: EQ-007. Reads of one table are congruent in their
    // indices. Arithmetic may establish equality of those indices
    // even when different expressions occur in the two reads.
    const auto* eq = std::get_if<k::Eq>(&goal.node);
    if (!observations_ || !eq)
        return std::nullopt;
    const auto* left = std::get_if<k::Element>(&eq->lhs.node);
    const auto* right = std::get_if<k::Element>(&eq->rhs.node);
    if (!left || !right || left->domain != right->domain || left->arguments.size() != 2 ||
        right->arguments.size() != 2 || left->arguments[0] != right->arguments[0])
        return std::nullopt;
    const auto& a = left->arguments[1];
    const auto& b = right->arguments[1];
    const k::Type type{k::kMathInteger};
    if (k::type_of(context_, binders_, a) != type || k::type_of(context_, binders_, b) != type)
        return std::nullopt;
    auto indices = by_arithmetic(k::Proposition::equality(type, a, b), *known);
    if (!indices)
        return std::nullopt;
    auto abstract = k::Term::element(left->domain, k::shift(left->arguments[0], 1), k::Term::variable(k::VarIndex{0}));
    auto motive = k::Proposition::equality(eq->type, std::move(abstract), k::shift(eq->rhs, 1));
    return k::ProofTerm::equality_elimination(type, a, b, std::move(motive), std::move(*indices),
                                              k::ProofTerm::reflexivity());
}

// EQ-007. Distinct observations of the same function exclude a common
// argument. Split the requested equality itself. In the equal arm the
// transported observation must contradict the actual negative premise.
std::optional<k::ProofTerm> Prover::by_distinct_indices(const k::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (!equality)
        return std::nullopt;
    const auto& test = equality->lhs;
    const auto* comparison = std::get_if<k::Prim>(&test.node);
    if (!comparison || comparison->op != k::PrimOp::Equal || comparison->type != k::kMathInteger ||
        comparison->arguments.size() != 2 || goal != k::predicate(test, false))
        return std::nullopt;
    const auto known = facts();
    const auto conflict = [&]() -> std::optional<k::ProofTerm> {
        std::size_t visits = 0;
        for (const auto& fact : *known) {
            if (++visits > 128)
                break;
            const auto* denied = std::get_if<k::Eq>(&fact.proposition.node);
            if (!denied || denied->type != k::Type{k::kBoolean} || proposition_size(fact.proposition, 513) > 512 ||
                !reads_at(denied->lhs, comparison->arguments[0]) || !reads_at(denied->lhs, comparison->arguments[1]) ||
                fact.proposition != k::predicate(denied->lhs, false))
                continue;
            if (auto proof = guard_conflict(denied->lhs))
                return proof;
        }
        return std::nullopt;
    };
    auto result = branches(goal, test, conflict, [&] { return by_assumption(goal); });
    if (result)
        ++splits_.cases;
    return result;
}

// SPEC: FORALL-001, EQ-007. A negative branch is impossible when
// equality transport or a quantified implication proves the guard.
// Cite both pieces of evidence, including the actual branch premise.
std::optional<k::ProofTerm> Prover::guard_conflict(const k::Term& condition) {
    auto negative = k::predicate(condition, false);
    if (proposition_size(negative, 513) > 512)
        return std::nullopt;
    auto denied = by_assumption(negative);
    if (!denied)
        return std::nullopt;
    auto proof = by_equal_guard(condition);
    if (!proof)
        proof = by_observed_guard(condition);
    if (!proof)
        return std::nullopt;
    std::vector<k::ArithmeticFact> conflict;
    conflict.push_back({k::predicate(condition, true), k::Box<k::ProofTerm>{std::move(*proof)}});
    conflict.push_back({std::move(negative), k::Box<k::ProofTerm>{std::move(*denied)}});
    if (auto refutation = by_arithmetic(k::Proposition::falsity(), conflict))
        return k::ProofTerm::falsity_elimination(std::move(*refutation));
    return std::nullopt;
}

// SPEC: EQ-007. Equal inputs cannot yield unequal observations of a
// single function. Transport the equality guard in full, including
// the conditions of any partial lookups.
std::optional<k::ProofTerm> Prover::by_equal_guard(const k::Term& condition) {
    const auto* test = std::get_if<k::Prim>(&condition.node);
    if (!test || test->op != k::PrimOp::Equal || test->type != k::kMathInteger || test->arguments.size() != 2)
        return std::nullopt;
    const auto guard = k::predicate(condition, true);
    const auto known = facts();
    std::size_t visits = 0;
    for (const auto& fact : *known) {
        if (++visits > 128)
            break;
        const auto* eq = std::get_if<k::Eq>(&fact.proposition.node);
        if (!eq || eq->type != k::Type{k::kMathInteger} || eq->lhs == eq->rhs)
            continue;
        auto motive = obligations::rewrite_context(guard, eq->lhs);
        if (!motive || !can_instantiate(*motive, eq->rhs))
            continue;
        if (!definitional(k::instantiate(*motive, eq->rhs)))
            continue;
        return k::ProofTerm::equality_elimination(eq->type, eq->lhs, eq->rhs, std::move(*motive), *fact.evidence,
                                                  k::ProofTerm::reflexivity());
    }
    return std::nullopt;
}

// The same from `known`, attempting first the facts connected to the goal
// (relevance.hpp), whose evidence alone then enters the proof.
std::optional<k::ProofTerm> Prover::by_arithmetic(const k::Proposition& goal,
                                                  const std::vector<k::ArithmeticFact>& known) const {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr && !std::holds_alternative<k::Falsity>(goal.node)) {
        return std::nullopt;
    }
    const bool stated = equality == nullptr || equality->type.is_integer();
    if (stated && equality != nullptr) {
        const std::vector<bool> connected = connected_facts(known, goal);
        if (std::ranges::contains(connected, false)) {
            if (auto proof = refuted(known, connected, goal)) {
                return proof;
            }
        }
    }
    auto proof = refuted(known, std::vector<bool>(known.size(), true), stated ? goal : k::Proposition::falsity());
    if (!proof) {
        return std::nullopt;
    }
    return stated ? proof : k::ProofTerm::falsity_elimination(std::move(*proof));
}

// Evidence for `goal` by linear arithmetic from the facts of `known` that
// `chosen` marks. One equating floating or structured values states nothing
// linear arithmetic reads, and the kernel refuses a step that cites it.
std::optional<k::ProofTerm> Prover::refuted(const std::vector<k::ArithmeticFact>& known,
                                            const std::vector<bool>& chosen, const k::Proposition& goal) const {
    const auto cited = [&](std::size_t index) {
        return chosen[index] && std::get<k::Eq>(known[index].proposition.node).type.is_integer();
    };
    std::vector<k::Proposition> propositions;
    for (std::size_t index = 0; index < known.size(); ++index) {
        if (cited(index)) {
            propositions.push_back(known[index].proposition);
        }
    }
    auto certificate = refuter_.refute(binders_, propositions, goal);
    if (!certificate) {
        return std::nullopt;
    }
    std::vector<k::ArithmeticFact> used;
    for (std::size_t index = 0; index < known.size(); ++index) {
        if (cited(index)) {
            used.push_back(known[index]);
        }
    }
    return k::ProofTerm::linear_arithmetic(std::move(used), std::move(*certificate));
}

bool Prover::definitional(const k::Proposition& goal) const {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr)
        return false;
    const auto lhs = k::normalize(context_, equality->lhs, k::CoreLimits{});
    const auto rhs = k::normalize(context_, equality->rhs, k::CoreLimits{});
    return lhs && rhs && *lhs == *rhs;
}

k::Type Prover::type_of_variable(std::uint32_t index) const {
    return binders_[binders_.size() - 1 - index];
}

// The values premises give through a conversion: `int(x) == 178` says that `x`
// is 178, which a goal that converts `x` to another type needs.
std::vector<Equality> Prover::converted_values(const std::vector<k::ArithmeticFact>& known) const {
    std::vector<Equality> values;
    for (const k::ArithmeticFact& fact : known) {
        const auto& equality = std::get<k::Eq>(fact.proposition.node);
        const auto* conversion = std::get_if<k::Prim>(&equality.lhs.node);
        if (conversion == nullptr || conversion->op != k::PrimOp::Convert) {
            continue;
        }
        const k::Term& converted = conversion->arguments.front();
        const auto value = k::normalize(context_, equality.rhs, k::CoreLimits{});
        const auto* literal = value ? std::get_if<k::Literal>(&value->node) : nullptr;
        const auto type = k::type_of(context_, binders_, converted);
        if (literal == nullptr || std::holds_alternative<k::Literal>(converted.node) || !type || !type->is_integer() ||
            !k::is_representable(type->integer_type(), literal->value)) {
            continue;
        }
        k::Term own = k::Term::literal(type->integer_type(), literal->value);
        if (auto proof = by_arithmetic(k::Proposition::equality(*type, converted, own), known)) {
            values.push_back(Equality{*type, converted, std::move(own), std::move(*proof)});
        }
    }
    return values;
}

// Rewrites with the premises' equalities, and with equalities between
// variables that arithmetic establishes, until nothing applies; then closes
// what is left definitionally or by arithmetic.
std::optional<k::ProofTerm> Prover::rewrite_then_close(const k::Proposition& goal) {
    const auto facts_in_scope = facts();
    std::vector<Equality> known = converted_values(*facts_in_scope);
    // A truth value known only as an integer is one no other pass replaces, so
    // what is computed from it is followed here. A tag or a Boolean result
    // can also hide a comparison of known floating data. Expose both before
    // reducing the comparison, using only propositional equalities.
    const bool truths =
        std::ranges::contains(known, k::Type{k::kBoolean}, [](const Equality& value) { return value.type; }) ||
        std::ranges::any_of(*facts_in_scope, [](const k::ArithmeticFact& fact) {
            return std::get<k::Eq>(fact.proposition.node).type.is_float();
        });
    for (const auto& fact : *facts_in_scope) {
        const auto& equality = std::get<k::Eq>(fact.proposition.node);
        if (equality.type == k::Type{k::kBoolean} && !truths)
            continue;
        known.push_back(Equality{equality.type, equality.lhs, equality.rhs, *fact.evidence});
    }
    // The float comparisons and classes literal bounds decide, each by
    // rows of the kernel's table, rewritten first (float_bounds.hpp).
    FloatDecisions floats = float_decisions(goal, float_search());
    for (Equality& decided : decided_values(std::move(floats.decided))) {
        known.push_back(std::move(decided));
    }

    std::vector<Rewrite> steps;
    k::Proposition current = goal;
    std::size_t derivations = 0;
    for (int round = 0; round < 4; ++round) {
        const bool changed = rewrite(current, known, steps);
        std::vector<Equality> derived = derive(current, known, derivations);
        if (derived.empty() && !changed)
            break;
        for (auto& equality : derived)
            known.push_back(std::move(equality));
    }
    // Rewritten, the goal may compare other operands than it did as stated:
    // the value a result is known to equal, in place of the result.
    if (current != goal) {
        rewrite(current, decided_values(float_decisions(current, float_search()).decided), steps);
    }

    // A goal arithmetic does not close may be a row of the float lemma
    // table once rewritten (float_rows.hpp).
    std::optional<k::ProofTerm> proof =
        definitional(current) ? k::ProofTerm::reflexivity() : by_arithmetic(current).or_else([&] {
            return float_row_evidence(current, float_search(), float_budget_);
        });
    // Rewriting can expose a product or a quotient previously hidden
    // behind a local, function result or refinement equality. Do not lose
    // the nonlinear strategies merely because this is the rewriting pass.
    if (!proof && !induction_at_ && current != goal) {
        const auto rewritten_facts = facts();
        proof = nonlinear_evidence(refuter_, binders_, *rewritten_facts, current);
        if (!proof) {
            proof = quotient_evidence(refuter_, binders_, *rewritten_facts, current);
        }
    }
    if (!proof) {
        // A wide coefficient can leave more possible wraps than the
        // linear search can enumerate. Try a small set of scaled premises.
        constexpr std::size_t max_scaled = 6;
        constexpr std::size_t max_nodes = 256;
        std::vector<k::ArithmeticFact> scaled;
        for (const auto& fact : *facts_in_scope) {
            if (proposition_size(fact.proposition, max_nodes) >= max_nodes) {
                continue;
            }
            if (auto derived = scaled_equality(fact)) {
                scaled.push_back(std::move(*derived));
                if (scaled.size() == max_scaled) {
                    break;
                }
            }
        }
        if (!scaled.empty()) {
            proof = by_arithmetic(current, scaled);
            if (!proof && scaled.size() + facts_in_scope->size() <= k::CoreLimits{}.max_arithmetic_facts) {
                scaled.insert(scaled.end(), facts_in_scope->begin(), facts_in_scope->end());
                proof = by_arithmetic(current, scaled);
            }
        }
    }
    if (!proof) {
        proof = by_decided_premises(current);
    }
    if (!proof) {
        proof = by_valued_premises(current);
    }
    // A truth value no decision closed, such as what `-x` has of `x`, may be
    // one in either case.
    if (!proof && current != goal) {
        proof = by_boolean_values(current);
    }
    // SPEC: VERIFIED-014, VERIFIED-020, VERIFIED-025, LOOP-005. A checked
    // summary, path equality or invariant can expose a conditional value
    // only after replacing a version by what the premise says it equals.
    // Prove both arms with the existing case budget before replaying every
    // equality elimination back to the original goal.
    if (!proof && !induction_at_ && current != goal && splitting_rewrites_.size() < kMaxCaseSplits &&
        std::ranges::none_of(splitting_rewrites_, [&](const auto& active) {
            return active.first == binders_.size() && active.second == current;
        })) {
        // A branch can rewrite its own value back to the same selection.
        // Let that branch try other strategies instead of splitting it
        // recursively until the process stack is exhausted.
        splitting_rewrites_.emplace_back(binders_.size(), current);
        proof = by_conditional(current);
        splitting_rewrites_.pop_back();
    }
    // SPEC: EQ-007, PROOF-002. A chain may introduce a value on either
    // side of an equation. If the original orientation failed, try replacing
    // variables by their definitions. Each reversal is itself equality
    // elimination at reflexivity. Replay only the successful chain.
    if (!proof && !induction_at_ && std::holds_alternative<k::Eq>(goal.node)) {
        bool reversed = false;
        for (auto& equality : known) {
            if (!std::holds_alternative<k::Var>(equality.rhs.node) ||
                std::holds_alternative<k::Var>(equality.lhs.node) || occurs(equality.lhs, equality.rhs))
                continue;
            auto motive = k::Proposition::equality(equality.type, k::shift(equality.rhs, 1), variable(0));
            equality.evidence =
                k::ProofTerm::equality_elimination(equality.type, equality.lhs, equality.rhs, std::move(motive),
                                                   std::move(equality.evidence), k::ProofTerm::reflexivity());
            std::swap(equality.lhs, equality.rhs);
            reversed = true;
        }
        if (reversed) {
            current = goal;
            steps.clear();
            if (rewrite(current, known, steps)) {
                if (definitional(current))
                    proof = k::ProofTerm::reflexivity();
                else
                    proof = by_arithmetic(current);
            }
        }
    }
    if (!proof)
        return float_cases(goal, floats.cases, float_search(), float_budget_);
    for (auto& step : std::views::reverse(steps)) {
        proof = k::ProofTerm::equality_elimination(step.equality.type, step.equality.lhs, step.equality.rhs,
                                                   step.motive, step.equality.evidence, std::move(*proof));
    }
    return proof;
}

// Evidence for `goal` by arithmetic from the facts in scope and what the
// comparisons and classes of floating values in them come to, each decided by
// the others: a path no value takes closes every goal.
std::optional<k::ProofTerm> Prover::by_decided_premises(const k::Proposition& goal) {
    if (float_budget_.decided >= kMaxDecidedPremises) {
        return std::nullopt;
    }
    const std::vector<FloatDecision> decisions = float_premise_decisions(float_search());
    if (decisions.empty()) {
        return std::nullopt;
    }
    ++float_budget_.decided;
    std::vector<k::ArithmeticFact> known = *facts();
    for (const FloatDecision& decided : decisions) {
        known.push_back(k::ArithmeticFact{k::Proposition::equality(k::Type{k::kBoolean}, decided.atom, decided.value),
                                          k::Box<k::ProofTerm>{decided.evidence}});
    }
    return by_arithmetic(goal, known);
}

FloatSearch Prover::float_search() {
    return {&context_, [this] { return premises_in_scope(); }, binders_,
            [this](const k::Proposition& next) { return prove(next); },
            [this](const k::Term& term) -> std::optional<IntegerBounds> {
                const auto ranges = operand_ranges(refuter_, binders_, *facts(), std::span{&term, 1});
                if (ranges.empty()) {
                    return std::nullopt;
                }
                const auto& range = ranges.front();
                const auto low = k::Term::literal(range.type, range.low);
                const auto high = k::Term::literal(range.type, range.high);
                auto below = by_arithmetic(at_most(range.type, low, term));
                auto above = by_arithmetic(at_most(range.type, term, high));
                if (!below || !above) {
                    return std::nullopt;
                }
                return IntegerBounds{range.type, low, high, std::move(*below), std::move(*above)};
            }};
}

namespace {

// Charge every copy of the argument *before* allocating the instance.
// A bound on the number of rewrites alone permits exponential growth.
struct Expansion {
    const k::Term& argument;
    std::size_t remaining;

    bool term(const k::Term& value, std::size_t index, unsigned depth, bool replace = true) {
        if (depth >= 256 || remaining == 0)
            return false;
        const auto* variable = std::get_if<k::Var>(&value.node);
        if (replace && variable && variable->index.value == index) {
            return term(argument, 0, depth, false);
        }
        --remaining;
        return std::visit(
            [&](const auto& node) {
                if constexpr (requires { node.arguments; }) {
                    for (const auto& child : node.arguments) {
                        if (!term(child, index, depth + 1, replace))
                            return false;
                    }
                }
                return true;
            },
            value.node);
    }

    bool proposition(const k::Proposition& body, std::size_t index, unsigned depth) {
        if (depth >= 256 || remaining == 0)
            return false;
        --remaining;
        return std::visit(
            [&](const auto& node) {
                if constexpr (requires { node.lhs; }) {
                    return term(node.lhs, index, depth + 1) && term(node.rhs, index, depth + 1);
                } else if constexpr (requires { node.body; }) {
                    return proposition(*node.body, index + 1, depth + 1);
                } else if constexpr (requires { node.left; }) {
                    return proposition(*node.left, index, depth + 1) && proposition(*node.right, index, depth + 1);
                } else if constexpr (requires { node.premise; }) {
                    return proposition(*node.premise, index, depth + 1) &&
                           proposition(*node.conclusion, index, depth + 1);
                } else {
                    return std::holds_alternative<k::Falsity>(body.node);
                }
            },
            body.node);
    }
};

} // namespace

bool Prover::can_instantiate(const k::Proposition& body, const k::Term& argument) {
    const auto limit = std::min<std::size_t>(8192, substitution_nodes_left_);
    Expansion expansion{argument, limit};
    if (!expansion.proposition(body, 0, 0))
        return false;
    substitution_nodes_left_ -= limit - expansion.remaining;
    return true;
}

// Rewrites left to right wherever a left side occurs, never with an
// equality whose right side contains its left side.
bool Prover::rewrite(k::Proposition& current, const std::vector<Equality>& known, std::vector<Rewrite>& steps) {
    bool changed = false;
    for (std::size_t budget = 0; budget < kMaxRewrites; ++budget) {
        bool applied = false;
        for (const auto& equality : std::views::reverse(known)) {
            if (equality.lhs == equality.rhs || occurs(equality.rhs, equality.lhs))
                continue;
            // The context abstracts every occurrence. A repeated left side
            // was reintroduced by another equality, possibly through a cycle.
            if (std::ranges::any_of(steps, [&](const Rewrite& step) { return step.equality.lhs == equality.lhs; }))
                continue;
            auto motive = obligations::rewrite_context(current, equality.lhs);
            if (!motive || !can_instantiate(*motive, equality.rhs))
                continue;
            current = k::instantiate(*motive, equality.rhs);
            steps.push_back(Rewrite{equality, std::move(*motive)});
            applied = true;
            break;
        }
        if (!applied)
            break;
        changed = true;
    }
    return changed;
}

// Equalities between a variable of the goal and another variable of the
// same type, where arithmetic over the premises proves them.
std::vector<Equality> Prover::derive(const k::Proposition& current, const std::vector<Equality>& known,
                                     std::size_t& derivations) const {
    std::vector<Equality> derived;
    const auto* equality = std::get_if<k::Eq>(&current.node);
    if (equality == nullptr)
        return derived;
    std::set<std::uint32_t> mentioned;
    variables_of(equality->lhs, mentioned, observations_);
    variables_of(equality->rhs, mentioned, observations_);
    for (const std::uint32_t variable : mentioned) {
        if (variable >= binders_.size())
            continue;
        // SPEC: CXXTYPE-012, EQ-007. The exact integer underlying a
        // natural binder may itself be converted to @Z under a product
        // or a quotient. Transport only a proven same-domain conversion.
        if (type_of_variable(variable) == k::Type{k::kMathInteger} && derivations < kMaxDerivations) {
            const auto value = k::Term::variable(k::VarIndex{variable});
            const auto cast = converted(k::kMathInteger, value);
            if (occurs(equality->lhs, cast) || occurs(equality->rhs, cast)) {
                ++derivations;
                const auto type = type_of_variable(variable);
                if (auto proof = by_arithmetic(k::Proposition::equality(type, cast, value), {}))
                    derived.push_back(Equality{type, cast, value, std::move(*proof)});
            }
        }
        for (std::uint32_t other = 0; other < binders_.size(); ++other) {
            if (other == variable || !(type_of_variable(other) == type_of_variable(variable))) {
                continue;
            }
            const auto lhs = k::Term::variable(k::VarIndex{variable});
            const auto rhs = k::Term::variable(k::VarIndex{other});
            const bool already = std::ranges::any_of(known, [&](const Equality& e) {
                return (e.lhs == lhs && e.rhs == rhs) || (e.lhs == rhs && e.rhs == lhs);
            });
            if (already || ++derivations > kMaxDerivations)
                continue;
            const k::Type type = type_of_variable(variable);
            const auto proposition = k::Proposition::equality(type, lhs, rhs);
            if (auto proof = by_arithmetic(proposition)) {
                derived.push_back(Equality{type, lhs, rhs, std::move(*proof)});
            }
        }
    }
    return derived;
}

// SPEC: FORALL-001, ARITH-007. The two endpoints may contain
// divisions with many independent sign cases. Prove antisymmetry
// on two fresh integers, then instantiate it at the exact endpoints.
// Both assumptions about their difference must be in scope or proved.
std::optional<k::ProofTerm> Prover::equal_by_gap(const k::Proposition& goal, const k::Term& gap) {
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto* eq = std::get_if<k::Eq>(&goal.node);
    if (!eq || eq->type != type)
        return std::nullopt;
    const bool reverse = minus(z, eq->rhs, eq->lhs) == gap;
    if (!reverse && minus(z, eq->lhs, eq->rhs) != gap)
        return std::nullopt;
    const auto a = variable(1);
    const auto b = variable(0);
    const auto zero = literal(z, 0);
    const auto delta = reverse ? minus(z, b, a) : minus(z, a, b);
    const auto nonpositive = k::predicate(k::Term::primitive(k::PrimOp::Less, z, {zero, delta}), false);
    const auto nonnegative = k::predicate(k::Term::primitive(k::PrimOp::Less, z, {delta, zero}), false);
    const auto same = k::Proposition::equality(type, a, b);
    const std::vector<Known> signs{{nonpositive, k::ProofTerm::hypothesis(k::HypothesisIndex{1})},
                                   {nonnegative, k::ProofTerm::hypothesis(k::HypothesisIndex{0})}};
    auto body = linear(refuter_, std::vector{type, type}, signs, same);
    if (!body)
        return std::nullopt;
    const auto statement = k::Proposition::for_all(
        type, k::Proposition::for_all(
                  type, k::Proposition::implication(nonpositive, k::Proposition::implication(nonnegative, same))));
    auto proof = k::ProofTerm::forall_introduction(
        type, k::ProofTerm::forall_introduction(
                  type, k::ProofTerm::implication_introduction(
                            nonpositive, k::ProofTerm::implication_introduction(nonnegative, std::move(*body)))));
    auto instance = instance_of(statement, std::move(proof), {eq->lhs, eq->rhs});
    if (!instance || instance->proposition != goal)
        return std::nullopt;
    return std::move(instance->evidence);
}

// SPEC: CXXTYPE-011, EQ-007. Two reconstructions related by a change
// of sign determine the sum (or difference) of the quotients. In the
// nonzero cases a nonzero gap would separate the signed remainders by
// at least the magnitude of the divisor.
std::optional<k::ProofTerm> Prover::by_division_signs(const k::Proposition& goal, const std::vector<k::Term>& quotients,
                                                      EvidenceBudget& kept) {
    if (quotients.size() != 2)
        return std::nullopt;
    constexpr auto z = k::kMathInteger;
    const k::Type type{z};
    const auto zero = literal(z, 0);
    const auto& a = std::get<k::Prim>(quotients[0].node).arguments;
    const auto& b = std::get<k::Prim>(quotients[1].node).arguments;
    const bool flip_x = a[0] != b[0];
    const bool flip_d = a[1] != b[1];
    for (std::size_t i = 0; i < 2; ++i) {
        if (a[i] != b[i] && !definitional(k::Proposition::equality(type, a[i], minus(z, zero, b[i]))))
            return std::nullopt;
    }
    const auto gap = k::Term::primitive(flip_x == flip_d ? k::PrimOp::SubWrap : k::PrimOp::AddWrap, z, quotients);
    const auto close = [&] {
        return by_arithmetic(goal);
    };
    const auto on_sign = [&](const k::Term& magnitude) -> std::optional<k::ProofTerm> {
        const auto compare = [&] {
            return prove_gap(goal, magnitude, gap, kept);
        };
        if (!flip_x)
            return compare();
        // Zero and its opposite are both nonnegative. Establish each
        // remainder separately there, using its own reconstruction.
        const auto vanishing = [&](std::size_t i) -> std::optional<GroundInstance> {
            const auto& args = std::get<k::Prim>(quotients[i].node).arguments;
            auto rem = k::Term::primitive(k::PrimOp::Remainder, z, args);
            auto bound = k::Proposition::equality(type, std::move(rem), zero);
            auto proof = prove_gap(bound, magnitude, quotients[i], kept);
            if (!proof)
                return std::nullopt;
            return GroundInstance{std::move(bound), std::move(*proof)};
        };
        const auto empty = [&]() -> std::optional<k::ProofTerm> {
            if (auto proof = close())
                return proof;
            return with_equality(
                goal, vanishing(0), [&] { return with_equality(goal, vanishing(1), close, kept); }, kept);
        };
        return branches(goal, k::Term::primitive(k::PrimOp::Equal, z, {a[0], zero}), empty, compare);
    };
    const auto positive = k::Term::primitive(k::PrimOp::Less, z, {zero, a[1]});
    const auto negative = k::Term::primitive(k::PrimOp::Less, z, {a[1], zero});
    const auto at_zero = [&]() -> std::optional<k::ProofTerm> {
        if (auto proof = close())
            return proof;
        // Use only the two sign hypotheses to establish d = 0. Carrying
        // both reconstructions here would split unrelated remainder cases.
        const std::vector<Known> signs{
            {k::predicate(positive, false), k::ProofTerm::hypothesis(k::HypothesisIndex{1})},
            {k::predicate(negative, false), k::ProofTerm::hypothesis(k::HypothesisIndex{0})}};
        auto equation = k::Proposition::equality(type, a[1], zero);
        auto proof = linear(refuter_, binders_, signs, equation);
        if (!proof)
            return std::nullopt;
        const auto scale = [&] {
            return with_equality(goal, scaled_zero(a[1], gap), close, kept);
        };
        return with_equality(goal, GroundInstance{std::move(equation), std::move(*proof)}, scale, kept);
    };
    const auto nonpositive = [&] {
        return branches(goal, negative, [&] { return on_sign(minus(z, zero, a[1])); }, at_zero);
    };
    return branches(goal, positive, [&] { return on_sign(a[1]); }, nonpositive);
}

// For a positive exact dividend, x = d*q implies d <= x when
// d >= 0. If q <= 0 the product d*(-q) would be negative.
std::optional<GroundInstance> Prover::exact_divisor_bound(const k::Term& q, EvidenceBudget& kept) {
    constexpr auto z = k::kMathInteger;
    const auto& args = std::get<k::Prim>(q.node).arguments;
    const auto& x = args[0];
    const auto& d = args[1];
    const auto goal = at_most(z, d, x);
    const auto zero = literal(z, 0);
    const auto one = literal(z, 1);
    const auto close = [&] {
        return by_arithmetic(goal);
    };
    Lemmas lemmas(refuter_);
    const auto bound = [&](const k::Term& factor) -> std::optional<k::ProofTerm> {
        const auto* lemma = lemmas.natural_product();
        if (!lemma)
            return std::nullopt;
        return with_equality(goal, instance_of(lemma->statement, lemma->proof, {d, factor}), close, kept);
    };
    const auto positive = k::Term::primitive(k::PrimOp::Less, z, {zero, q});
    auto proof =
        branches(goal, positive, [&] { return bound(minus(z, q, one)); }, [&] { return bound(minus(z, zero, q)); });
    if (!proof)
        return std::nullopt;
    return GroundInstance{goal, std::move(*proof)};
}

// SPEC: CXXTYPE-011, EQ-007. To prove (n%x)/d = r, first
// establish n%x = d*r + n%d. The resulting equality of a
// difference and a product cannot enter this decomposition again.
// The final comparison checks the independent reconstruction of
// (n%x)/d, including its own remainder bounds.
std::optional<k::ProofTerm> Prover::by_reduced_quotient(const k::Proposition& goal) {
    constexpr auto z = k::kMathInteger;
    const auto& eq = std::get<k::Eq>(goal.node);
    const auto operation = [](const k::Term& term, k::PrimOp kind) {
        const auto* op = std::get_if<k::Prim>(&term.node);
        return op && op->type == k::kMathInteger && op->op == kind && op->arguments.size() == 2 ? op : nullptr;
    };
    const bool reverse = operation(eq.rhs, k::PrimOp::Quotient) != nullptr;
    const auto& q = reverse ? eq.rhs : eq.lhs;
    const auto& r = reverse ? eq.lhs : eq.rhs;
    const auto* quotient = operation(q, k::PrimOp::Quotient);
    if (!quotient || !operation(r, k::PrimOp::Remainder))
        return std::nullopt;
    const auto& args = quotient->arguments;
    const auto* reduced = operation(args[0], k::PrimOp::Remainder);
    if (!reduced)
        return std::nullopt;
    const auto& d = args[1];
    const auto rest = k::Term::primitive(k::PrimOp::Remainder, z, {reduced->arguments[0], d});
    const auto equation = k::Proposition::equality(k::Type{z}, minus(z, args[0], rest), times(z, d, r));
    auto checked = by_division_order(equation);
    const std::vector<k::Type> types{k::Type{z}};
    const auto identity = k::int_row(rows::quot_rem, types);
    if (!checked || !identity)
        return std::nullopt;
    EvidenceBudget kept{kMaxKeptEvidence};
    const auto finish = [&] {
        return prove_gap(goal, d, minus(z, q, r), kept);
    };
    const auto reconstruct = [&] {
        auto fact = instance_of(*identity, k::ProofTerm::int_fact(rows::quot_rem, types), args);
        return with_equality(goal, std::move(fact), finish, kept);
    };
    return with_equality(goal, GroundInstance{equation, std::move(*checked)}, reconstruct, kept);
}

// SPEC: EQ-007, CXXTYPE-011. An exact quotient x/d = p
// gives x = d*p. Transport this identity under multiplication by
// y/x, so the two reconstructions share a multiple of d, even
// when y/x has a remainder. The gap is only a candidate, and the
// comparison must establish the goal in all three sign cases.
std::optional<k::ProofTerm> Prover::compose_divisions(const k::Proposition& goal, const std::vector<k::Term>& quotients,
                                                      EvidenceBudget& kept) {
    if (quotients.size() < 2)
        return std::nullopt;
    constexpr auto z = k::kMathInteger;
    const auto compare = [&](const k::Term& divisor, const k::Term& gap) {
        return prove_gap(goal, divisor, gap, kept);
    };
    const auto close = [&] {
        return by_arithmetic(goal);
    };
    const auto operands = [](const k::Term& q) -> const auto& {
        return std::get<k::Prim>(q.node).arguments;
    };
    const auto error = [&](const k::Term& q) {
        return minus(z, operands(q)[0], times(z, operands(q)[1], q));
    };
    // Let t = (n/d)/p and q = n/x where x = p*d. Multiplying
    // the outer reconstruction by d exposes the common divisor x.
    for (const auto& t : quotients) {
        const auto& inner = operands(t)[0];
        if (!std::ranges::contains(quotients, inner))
            continue;
        const auto& p = operands(t)[1];
        const auto& n = operands(inner)[0];
        const auto& d = operands(inner)[1];
        for (const auto& q : quotients) {
            if (q == inner || operands(q)[0] != n)
                continue;
            const auto& x = operands(q)[1];
            const bool product = x == times(z, d, p) || x == times(z, p, d);
            if (!product && p != k::Term::primitive(k::PrimOp::Quotient, z, {x, d}))
                continue;
            const auto finish = [&] {
                return compare(x, minus(z, q, t));
            };
            const auto scale = [&] {
                return with_scaled_division(goal, t, d, finish, kept);
            };
            if (auto proof = product ? scale() : with_equality(goal, scaled_zero(error(p), t), scale, kept))
                return proof;
        }
    }
    for (const auto& p : quotients) {
        const auto& x = operands(p)[0];
        const auto& d = operands(p)[1];
        for (const auto& q : quotients) {
            if (q == p)
                continue;
            if (quotients.size() == 2 && operands(q)[1] == d) {
                // x = d*p and y = d*q imply x*q = y*p.
                const auto second = [&] {
                    return with_equality(goal, scaled_zero(error(q), p), close, kept);
                };
                if (auto proof = with_equality(goal, scaled_zero(error(p), q), second, kept))
                    return proof;
            }
            const auto& y = operands(q)[0];
            const auto& e = operands(q)[1];
            // If x = d*p and q = y/p, compare q with (y*d)/x.
            // The scaled remainder is below d*p. Substitution for
            // x in the product with q needs its own equality proof.
            if (e == p && quotients.size() == 3) {
                for (const auto& t : quotients) {
                    if (operands(t)[1] != x || (operands(t)[0] != times(z, y, d) && operands(t)[0] != times(z, d, y)))
                        continue;
                    const auto finish = [&] {
                        return compare(x, minus(z, t, q));
                    };
                    const auto scale = [&] {
                        return with_scaled_division(goal, q, d, finish, kept);
                    };
                    if (auto proof = with_equality(goal, scaled_zero(error(p), q), scale, kept))
                        return proof;
                }
            }
            if (quotients.size() == 2 && e == x && y == d) {
                const auto second = [&] {
                    return with_equality(goal, exact_divisor_bound(q, kept), close, kept);
                };
                return with_equality(goal, exact_divisor_bound(p, kept), second, kept);
            }
            if (quotients.size() == 3) {
                // Transport both exact equations to obtain xy = (de)(pq).
                const auto product = times(z, d, e);
                for (const auto& t : quotients) {
                    if (operands(t)[0] != times(z, x, y) || operands(t)[1] != product)
                        continue;
                    const auto finish = [&] {
                        return compare(product, minus(z, t, times(z, p, q)));
                    };
                    const auto second = [&] {
                        return with_equality(goal, scaled_zero(error(q), times(z, d, p)), finish, kept);
                    };
                    if (auto proof = with_equality(goal, scaled_zero(error(p), y), second, kept))
                        return proof;
                }
            }
            // For p = (n/e)/d and q = (n/d)/e the two residuals
            // occupy the same interval [0, de). Bound each before
            // comparing the two possible quotients by de.
            if (quotients.size() == 4 && std::ranges::contains(quotients, x) && std::ranges::contains(quotients, y) &&
                operands(x)[1] == e && operands(y)[1] == d && operands(x)[0] == operands(y)[0]) {
                Lemmas lemmas(refuter_);
                const auto* lemma = lemmas.natural_product();
                if (!lemma)
                    return std::nullopt;
                const auto one = literal(z, 1);
                auto positive = instance_of(lemma->statement, lemma->proof, {minus(z, d, one), minus(z, e, one)});
                const auto finish = [&] {
                    return compare(times(z, d, e), minus(z, p, q));
                };
                const auto second = [&] {
                    return with_scaled_division(goal, q, d, finish, kept);
                };
                const auto first = [&] {
                    return with_scaled_division(goal, p, e, second, kept);
                };
                return with_equality(goal, std::move(positive), first, kept);
            }
            if (e != x || quotients.size() < 3)
                continue;
            const auto direct = k::Term::primitive(k::PrimOp::Quotient, z, {y, d});
            if (!std::ranges::contains(quotients, direct))
                continue;
            const auto combine = [&]() -> std::optional<k::ProofTerm> {
                auto gap = minus(z, direct, times(z, p, q));
                const auto rem = k::Term::primitive(k::PrimOp::Remainder, z, {y, x});
                const auto reduced = k::Term::primitive(k::PrimOp::Quotient, z, {rem, d});
                if (std::ranges::contains(quotients, reduced))
                    gap = minus(z, gap, reduced);
                return compare(d, gap);
            };
            if (auto proof = with_equality(goal, scaled_zero(error(p), q), combine, kept))
                return proof;
        }
    }
    return std::nullopt;
}

} // namespace cppl::automation::detail
