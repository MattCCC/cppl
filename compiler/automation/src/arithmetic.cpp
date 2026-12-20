#include "arithmetic.hpp"

#include "arithmetic_prover.hpp"
#include "bit_bounds.hpp"
#include "boolean_cases.hpp"
#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/conversion.hpp"
#include "cppl/obligations/obligation.hpp"
#include "decidable_sides.hpp"
#include "decided_cases.hpp"
#include "evidence_size.hpp"
#include "float_lemmas.hpp"
#include "float_rows.hpp"
#include "nonlinear.hpp"
#include "quotients.hpp"
#include "refuter.hpp"
#include "relevance.hpp"
#include "scope.hpp"
#include "selections.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <tuple>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation::detail {

std::optional<k::ProofTerm> Prover::prove_observations(const k::Proposition& goal) {
    observations_ = true;
    return prove(goal);
}

std::optional<k::ProofTerm> Prover::prove(const k::Proposition& goal) {
    // Each speculative induction target starts a fresh search.
    const std::size_t max_steps = induction_at_ ? 256 : (observations_ ? 512 : 32768);
    if (search_steps_ >= max_steps || search_depth_ >= 256 || refuter_.given_up())
        return std::nullopt;
    ++search_steps_;
    ++search_depth_;
    struct LeaveDepth {
        unsigned& depth;
        ~LeaveDepth() {
            --depth;
        }
    } leave{search_depth_};
    // A premise can be a quantified refinement, a finite-support witness,
    // an extensional observation law or an induction hypothesis. Use it
    // as stated before opening more binders or decomposing it.
    if (!premises_.empty()) {
        if (auto assumed = by_assumption(goal)) {
            return assumed;
        }
    }
    if (const auto* quantified = std::get_if<k::Forall>(&goal.node)) {
        // The dedicated induction pass can also induct inside a motive.
        // Its successor introduces a synthetic predecessor binder; that
        // binder is not itself a new induction target. The floor is set
        // independently in the base and successor branch below.
        // A conjunction may contain independent universal claims. Their
        // induction hypotheses have disjoint scopes. Never select the
        // synthetic predecessor introduced inside a step as another root.
        const bool root_induction =
            induction_at_ && induction_active_ == 0 && induction_roots_ < 8 && binders_.size() >= *induction_at_;
        const bool nested_induction = induction_active_ > 0 && induction_active_ < 4 &&
                                      induction_nested_attempts_ < 12 && binders_.size() >= induction_floor_;
        const auto motive =
            (root_induction || nested_induction) && searching_ == introductions_open_ && quantified->binder.is_integer()
                ? k::induction_motive(quantified->binder.integer_type(), *quantified->body)
                : std::nullopt;
        if (motive) {
            if (root_induction)
                ++induction_roots_;
            else
                ++induction_nested_attempts_;
            ++induction_active_;
            const auto saved_floor = induction_floor_;
            const auto type = quantified->binder.integer_type();
            const auto base = k::induction_base(type, *motive);
            const auto step = k::induction_step(type, *motive);
            induction_floor_ = binders_.size();
            auto zero = prove(base);
            induction_floor_ = binders_.size() + 1;
            auto successor = zero ? prove(step) : std::nullopt;
            induction_floor_ = saved_floor;
            --induction_active_;
            if (zero && successor)
                return k::ProofTerm::unsigned_induction(quantified->binder, std::move(*zero), std::move(*successor));
            // The chosen binder may be irrelevant to this conjunct. Try
            // introduction and continue looking beneath it within budget.
        }
        binders_.push_back(quantified->binder);
        auto body = prove(*quantified->body);
        binders_.pop_back();
        if (!body)
            return std::nullopt;
        return k::ProofTerm::forall_introduction(quantified->binder, std::move(*body));
    }
    if (const auto* implication = std::get_if<k::Implies>(&goal.node)) {
        premises_.push_back(Premise{*implication->premise, binders_.size()});
        premises_.back().stamp = ++stamps_;
        premises_.back().nodes = proposition_size(premises_.back().proposition, kMaxSearchedNodes);
        auto body = prove(*implication->conclusion);
        premises_.pop_back();
        if (!body)
            return std::nullopt;
        return k::ProofTerm::implication_introduction(*implication->premise, std::move(*body));
    }
    if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
        if (searching_ == 0 && !induction_at_ && premises_.empty()) {
            if (auto shared = bitwise_conjunction(refuter_.context(), binders_, goal)) {
                return shared;
            }
        }
        if (searching_ == 0) {
            if (auto fact = restating()) {
                auto body = under_premise(fact->proposition, [&] { return prove(goal); }, true);
                if (!body)
                    return std::nullopt;
                return k::ProofTerm::implication_elimination(k::Proposition::implication(fact->proposition, goal),
                                                             std::move(*body), *fact->evidence);
            }
        }
        // A side proven gives back what it spent, so each claim of a
        // conjunction is searched within the same bounds as on its own,
        // and a failing one still ends the search at its first side.
        const auto budget = std::tuple{splits_,           selection_splits_,    implied_premises_,
                                       witness_attempts_, quantified_attempts_, instance_searches_,
                                       instanced_goals_};
        const auto cases = std::tuple{boolean_budget_.splits, boolean_budget_.restated};
        auto left = prove(*conjunction->left);
        if (!left)
            return std::nullopt;
        std::tie(splits_, selection_splits_, implied_premises_, witness_attempts_, quantified_attempts_,
                 instance_searches_, instanced_goals_) = budget;
        if (cases != std::tuple{boolean_budget_.splits, boolean_budget_.restated} &&
            cases_given_back_ < kMaxCasesGivenBack) {
            ++cases_given_back_;
            std::tie(boolean_budget_.splits, boolean_budget_.restated) = cases;
        }
        // SPEC: PROOF-002, FORALL-001. A later observation may need
        // exactly the conditional index bounds just proved on the
        // left. Discharge this cut with the left proof once. Neither
        // branch can assume the right conjunct.
        if (observations_ && !rewriting_ && !decided_first_ && searching_ == 0 &&
            proposition_size(goal, 1025) <= 1024 && selection_in(*conjunction->left, {})) {
            auto rest = under_premise(*conjunction->left, [&]() -> std::optional<k::ProofTerm> {
                auto right = prove(*conjunction->right);
                if (!right)
                    return std::nullopt;
                return k::ProofTerm::conjunction_introduction(k::ProofTerm::hypothesis(k::HypothesisIndex{0}),
                                                              std::move(*right));
            });
            if (rest)
                return k::ProofTerm::implication_elimination(k::Proposition::implication(*conjunction->left, goal),
                                                             std::move(*rest), std::move(*left));
            return std::nullopt;
        }
        auto right = prove(*conjunction->right);
        if (!right)
            return std::nullopt;
        return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
    }
    if (bitvector_search_)
        return by_bitvectors(goal);
    if (smt_)
        return by_smt(goal, 0);
    ++searching_;
    auto searched = search(goal);
    --searching_;
    return searched;
}

// SPEC: INDUCT-001, INDUCT-005, FORALL-001. A recurrence may only hold
// below the length n. Keep that length and every input fixed while
// proving the observation at each i <= n. Specializing the result back
// at n requires both range proofs and the original goal, verbatim.
std::optional<k::ProofTerm> Prover::by_prefix_induction(const k::Proposition& goal) {
    constexpr auto z = k::kMathInteger;
    const auto* eq = std::get_if<k::Eq>(&goal.node);
    if (!eq || premises_.empty() || proposition_size(goal, 513) > 512)
        return std::nullopt;
    const auto observed = [](const k::Term& term) -> const k::Element* {
        if (const auto* element = std::get_if<k::Element>(&term.node))
            return element;
        if (const auto* op = std::get_if<k::Prim>(&term.node)) {
            for (const auto& arg : op->arguments)
                if (const auto* element = std::get_if<k::Element>(&arg.node))
                    return element;
        }
        return nullptr;
    };
    const auto* left = observed(eq->lhs);
    const auto* right = observed(eq->rhs);
    if (const auto* relation = std::get_if<k::Prim>(&eq->lhs.node);
        !right && relation && k::is_comparison(relation->op) && relation->arguments.size() == 2 &&
        std::holds_alternative<k::Element>(relation->arguments[0].node))
        right = std::get_if<k::Element>(&relation->arguments[1].node);
    if (left && right && left->arguments.size() == 2 && right->arguments.size() == 2 &&
        std::holds_alternative<k::Var>(left->arguments[1].node) &&
        std::holds_alternative<k::Prim>(right->arguments[1].node))
        std::swap(left, right);
    const auto* read = left ? left : right;
    if (!read || read->arguments.size() != 2)
        return std::nullopt;
    const auto& end = read->arguments[1];
    // Two folds may agree up to i and continue on just one side.
    // First prove equality at the shared position. The original
    // offset and the update still have to follow from the recurrence.
    if (const auto* offset = std::get_if<k::Prim>(&end.node);
        offset && offset->op == k::PrimOp::AddWrap && offset->type == z && offset->arguments.size() == 2 && left &&
        right && right->arguments.size() == 2 && offset->arguments.front() == right->arguments[1] &&
        std::holds_alternative<k::Var>(right->arguments[1].node)) {
        const auto& index = right->arguments[1];
        auto a = k::Term::element(left->domain, left->arguments[0], index);
        auto b = k::Term::element(right->domain, right->arguments[0], index);
        if (k::type_of(context_, binders_, a) != k::Type{z} || k::type_of(context_, binders_, b) != k::Type{z})
            return std::nullopt;
        auto same = k::Proposition::equality(k::Type{z}, std::move(a), std::move(b));
        auto prefix = by_prefix_induction(same);
        if (!prefix)
            return std::nullopt;
        auto rest = under_premise(same, [&] { return by_ground_instances(goal, &index); });
        if (!rest)
            return std::nullopt;
        return k::ProofTerm::implication_elimination(k::Proposition::implication(std::move(same), goal),
                                                     std::move(*rest), std::move(*prefix));
    }
    // A length can also be the integer field of a fixed input value.
    // Generalize the projection alone, keeping its subject unchanged.
    const auto* field = std::get_if<k::Projection>(&end.node);
    if (!std::holds_alternative<k::Var>(end.node) &&
        (!field || field->arguments.size() != 1 || !std::holds_alternative<k::Var>(field->arguments.front().node)))
        return std::nullopt;
    if (k::type_of(context_, binders_, end) != k::Type{z})
        return std::nullopt;

    // This match selects a search strategy only. Every equation and
    // side condition used in the step must follow in the step's scope.
    const auto subject = k::shift(read->arguments.front(), 1);
    std::size_t remaining = 128;
    const auto advances = [&](auto&& self, const k::Proposition& p) -> bool {
        if (remaining == 0)
            return false;
        --remaining;
        if (const auto* guard = std::get_if<k::Implies>(&p.node))
            return self(self, *guard->conclusion);
        if (const auto* both = std::get_if<k::And>(&p.node))
            return self(self, *both->left) || self(self, *both->right);
        const auto* fact = std::get_if<k::Eq>(&p.node);
        const auto* next = fact ? std::get_if<k::Element>(&fact->lhs.node) : nullptr;
        if (!next || next->arguments.size() != 2 || next->arguments.front() != subject)
            return false;
        const auto* add = std::get_if<k::Prim>(&next->arguments[1].node);
        return add && add->op == k::PrimOp::AddWrap && add->type == z && add->arguments.size() == 2 &&
               add->arguments.front() == k::Term::variable(k::VarIndex{0});
    };
    const auto available = scope().available;
    if (std::ranges::none_of(*available, [&](const InScope& premise) {
            const auto* all = std::get_if<k::Forall>(&premise.proposition.node);
            return all && all->binder == k::Type{z} && advances(advances, *all->body);
        }))
        return std::nullopt;

    // Two tables may use distinct names for the same endpoint.
    // Transport the conclusion only after proving the actual equality.
    if (left && right && right->arguments.size() == 2 && end != right->arguments[1]) {
        const auto& other = right->arguments[1];
        if (k::type_of(context_, binders_, other) == k::Type{z}) {
            auto equality = by_arithmetic(k::Proposition::equality(k::Type{z}, other, end));
            auto context = obligations::rewrite_context(goal, other);
            if (equality && context && can_instantiate(*context, end)) {
                if (auto proof = prove_prefix(k::instantiate(*context, end), end))
                    return k::ProofTerm::equality_elimination(k::Type{z}, other, end, *context, std::move(*equality),
                                                              std::move(*proof));
            }
        }
    }
    return prove_prefix(goal, end);
}

// Evidence for a goal that is not a quantifier, an implication or a
// conjunction.
std::optional<k::ProofTerm> Prover::search(const k::Proposition& goal) {
    std::size_t nodes = proposition_size(goal, kMaxSearchedNodes);
    for (const Premise& premise : premises_) {
        nodes += premise.nodes;
    }
    refuter_.charge(nodes);
    if (refuter_.given_up()) {
        return std::nullopt;
    }
    // A goal that fails where its premises hold has no proof. Where every
    // binder and premise in scope was introduced by the goal the whole search
    // is for, that goal fails there too.
    if (refuter_.fails(binders_, premises_in_scope(), goal)) {
        if (searching_ == 1 && induction_active_ == 0) {
            refuter_.give_up();
        }
        return std::nullopt;
    }
    // First close trivial observation equalities and exact structured
    // facts without opening unrelated finite-support witnesses. Their
    // witnesses remain available to the bounded strategies below.
    if (auto assumed = by_assumption(goal))
        return assumed;
    if (std::holds_alternative<k::Eq>(goal.node) && definitional(goal))
        return k::ProofTerm::reflexivity();
    // SPEC: FORALL-001, EQ-007. An observed value often follows from
    // a conditional fact directly. Split the outer guard before
    // opening unrelated support witnesses or specializing quantifiers.
    if (observations_) {
        if (auto closed = by_arithmetic(goal))
            return closed;
        if (searching_ == 1 && rewriting_ && decided_first_) {
            if (auto difference = by_first_difference(goal))
                return difference;
            if (auto prefix = by_prefix_induction(goal))
                return prefix;
        }
        if (rewriting_ && !decided_first_ && searching_ == 1) {
            if (auto selected = by_index_equality(goal))
                return selected;
        }
        if (!rewriting_ && !decided_first_ && searching_ == 1) {
            if (auto selected = nested_case_split(goal, boolean_search(), decided_))
                return selected;
        }
        if (auto selected = by_premise_selection(goal))
            return selected;
        if (auto derived = by_derived_selection(goal))
            return derived;
        if (auto contradiction = by_zero_factor(goal))
            return contradiction;
        // The first decidable conjunct can select the disjunct. Both
        // branches must prove the entire original disjunction.
        if (const auto* either = std::get_if<k::Or>(&goal.node)) {
            const auto* side = &*either->left;
            while (const auto* both = std::get_if<k::And>(&side->node))
                side = &*both->left;
            if (const auto test = decide(*side); test && splits_.cases < kMaxCaseSplits) {
                const auto positive = k::predicate(*test, true);
                const auto negative = k::predicate(*test, false);
                if (!by_assumption(positive) && !by_assumption(negative) && !by_arithmetic(positive) &&
                    !by_arithmetic(negative)) {
                    ++splits_.cases;
                    const auto arm = [&] {
                        return prove(goal);
                    };
                    if (auto split = branches(goal, *test, arm, arm))
                        return split;
                }
            }
        }
        // A negative comparison may expose the index needed for a
        // universal premise. Only split a typed Boolean, never an
        // arbitrary proposition, and do so only at an outer leaf.
        if (rewriting_ && !decided_first_ && searching_ == 1 && splits_.cases < kMaxCaseSplits) {
            auto test = decide(goal);
            if (const auto* eq = std::get_if<k::Eq>(&goal.node);
                eq && eq->type == k::Type{k::kBoolean} && std::holds_alternative<k::Literal>(eq->rhs.node))
                test = eq->lhs;
            if (test) {
                ++splits_.cases;
                const auto arm = [&] {
                    return prove(goal);
                };
                if (auto split = branches(goal, *test, arm, arm))
                    return split;
            }
        }
    }
    // SPEC: PROOFSRC-004, INDUCT-005. During the induction pass, try
    // positive alternatives before opening unrelated existential premises
    // (for example a set's finite support). Keep the enclosing search open
    // so refuting one side cannot refute the entire disjunction.
    const auto* existential = std::get_if<k::Exists>(&goal.node);
    const bool introduce_first = induction_at_ && searching_ == introductions_open_ + 1 &&
                                 (existential || std::holds_alternative<k::Or>(goal.node));
    if (introduce_first) {
        ++introductions_open_;
        auto chosen = existential ? by_witness(*existential) : by_disjunction(goal);
        --introductions_open_;
        if (chosen) {
            return chosen;
        }
    }
    // What the quantified equalities in scope state of the goal's own terms.
    if (auto instanced = by_ground_instances(goal)) {
        return instanced;
    }
    // Opening an irrelevant existential can exhaust search without
    // proving anything. Try it as a bounded strategy, not as a mandatory
    // decision which suppresses all other proof constructors on failure.
    if (auto opened = by_premise_witness(goal); opened && *opened) {
        return std::move(*opened);
    }
    if (auto cases = by_premise_cases(goal)) {
        return cases;
    }
    if (auto derived = by_derived_structure(goal))
        return derived;
    if (existential) {
        if (auto assumed = by_assumption(goal)) {
            return assumed;
        }
        if (auto specialized = by_quantified_premise(goal)) {
            return specialized;
        }
        if (!introduce_first) {
            if (auto witness = by_witness(*existential)) {
                return witness;
            }
        }
        return by_implied_or_selection(goal);
    }
    if (std::holds_alternative<k::Or>(goal.node)) {
        if (auto alternative = by_alternative_witness(goal))
            return alternative;
        if (auto specialized = by_quantified_premise(goal)) {
            return specialized;
        }
        if (!introduce_first) {
            if (auto chosen = by_disjunction(goal)) {
                return chosen;
            }
        }
        if (auto branch = by_conditional(goal)) {
            return branch;
        }
        if (auto cancelled = by_product_cancellation(goal))
            return cancelled;
        // Two floating values neither of which is a NaN are in one order or the
        // other, a row of the table that neither side is alone.
        if (rewriting_) {
            if (auto ordered = float_row_evidence(goal, float_search(), float_budget_)) {
                return ordered;
            }
        }
        return by_implied_or_selection(goal);
    }
    if (auto branch = by_conditional(goal)) {
        return branch;
    }
    if (auto closed = rewriting_ ? rewrite_then_close(goal) : by_arithmetic(goal)) {
        return closed;
    }
    if (auto settled = by_boolean_values(goal)) {
        return settled;
    }
    if (auto cancelled = by_product_cancellation(goal))
        return cancelled;
    // The nonlinear and quotient strategies build their own induction
    // proofs. Nesting those trees under each speculative induction branch
    // repeatedly duplicates subproofs before the search budget is charged.
    if (induction_at_) {
        if (!rewriting_) {
            if (auto bounded = by_operand_cases(goal))
                return bounded;
        }
        if (auto specialized = by_quantified_premise(goal))
            return specialized;
        return by_implied_or_selection(goal);
    }
    // Products of unknowns, related to their factors by lemmas the kernel
    // proves (nonlinear.hpp). Tried once, on the goal as it is stated.
    if (auto products = rewriting_ ? std::nullopt : nonlinear_evidence(refuter_, binders_, *facts(), goal)) {
        return products;
    }
    // Quotients by unknown divisors, by the integer lemma table (quotients.hpp).
    if (auto quotients = rewriting_ ? std::nullopt : quotient_evidence(refuter_, binders_, *facts(), goal)) {
        return quotients;
    }
    if (auto ordered = by_division_order(goal))
        return ordered;
    if (!rewriting_) {
        if (auto specialized = by_operand_cases(goal)) {
            return specialized;
        }
        if (auto signs = by_product_sign(goal)) {
            return signs;
        }
    }
    if (auto specialized = by_quantified_premise(goal)) {
        return specialized;
    }
    return by_implied_or_selection(goal);
}

// What is tried once nothing else closed a goal: an implication in scope
// whose premise is proven, then a premise something in scope refutes, then a
// case analysis on a premise's selection.
std::optional<k::ProofTerm> Prover::by_implied_or_selection(const k::Proposition& goal) {
    if (auto implied = by_implied_premise(goal)) {
        return implied;
    }
    if (auto excluded = by_refuted_premise(goal)) {
        return excluded;
    }
    if (auto selected = by_premise_selection(goal)) {
        return selected;
    }
    if (auto exposed = by_overflow_premise(goal)) {
        return exposed;
    }
    // Then cases on a comparison a premise states as a value.
    const BooleanSearch search = boolean_search();
    // A failed attempt gives back what its cases spent of the budgets
    // above; its own are bounded apart (`BooleanBudget`).
    const auto spent = std::tuple{splits_, selection_splits_, implied_premises_, witness_attempts_};
    auto split = boolean_case_split(goal, search, boolean_budget_);
    if (split)
        return split;
    std::tie(splits_, selection_splits_, implied_premises_, witness_attempts_) = spent;
    return by_derived_selection(goal);
}

// Evidence for an equality whose only unknowns are a few booleans, variables or
// comparisons, by cases on each: with a literal for every one of them the two
// sides compute, and are equal or not. Arithmetic reads an operator on two
// booleans as one on integers of unknown bits, related to neither's value.
std::optional<k::ProofTerm> Prover::by_boolean_values(const k::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr) {
        return std::nullopt;
    }
    const k::Type boolean{k::kBoolean};
    const auto is_boolean = [&](std::uint32_t index) {
        return type_of_variable(index) == boolean;
    };
    std::vector<k::Term> unknowns;
    if (!booleans_of(equality->lhs, is_boolean, unknowns) || !booleans_of(equality->rhs, is_boolean, unknowns) ||
        unknowns.size() > kMaxBooleanValues) {
        return std::nullopt;
    }
    if (unknowns.empty()) {
        return definitional(goal) ? std::optional{k::ProofTerm::reflexivity()} : std::nullopt;
    }
    const k::Term& unknown = unknowns.front();
    const auto motive = obligations::rewrite_context(goal, unknown);
    if (!motive) {
        return std::nullopt;
    }
    // The goal where a premise in scope states that `unknown` is `holds`.
    const auto valued = [&](bool holds,
                            std::optional<k::ProofTerm> stated = std::nullopt) -> std::optional<k::ProofTerm> {
        const auto value = k::Term::literal(k::kBoolean, holds ? 1 : 0);
        auto settled = by_boolean_values(k::instantiate(*motive, value));
        if (!settled && rewriting_ && is_float_test(unknown)) {
            return by_decided_premises(goal);
        }
        if (!settled) {
            return std::nullopt;
        }
        const auto states = k::Proposition::equality(boolean, unknown, value);
        if (!stated) {
            stated = by_assumption(states);
        }
        if (!stated) {
            stated = by_arithmetic(states);
        }
        if (!stated) {
            return std::nullopt;
        }
        return k::ProofTerm::equality_elimination(boolean, unknown, value, *motive, std::move(*stated),
                                                  std::move(*settled));
    };
    const std::vector<k::Proposition> premises = premises_in_scope();
    for (const bool holds : {true, false}) {
        if (std::ranges::contains(premises, k::predicate(unknown, holds))) {
            return valued(holds);
        }
    }
    // SPEC: ARITH-002, EQ-007. In the retry for conditional goals, a
    // branch can determine the last promoted comparison. Leave the first
    // passes their full arithmetic budget for existing proofs, including
    // parity with remainders. Always try to establish checked flags.
    if (const auto* operation = std::get_if<k::Prim>(&unknown.node);
        operation &&
        (k::is_representability(operation->op) ||
         (decided_first_ && unknowns.size() == 1 && equality->type != boolean && k::is_comparison(operation->op)))) {
        for (const bool holds : {true, false}) {
            // Equality elimination substitutes a Boolean value in the
            // motive. A proof of x = y alone cannot fill its premise
            // (x == y) = true, even when both are decided by arithmetic.
            const auto value = k::Term::literal(k::kBoolean, holds ? 1 : 0);
            const auto test = k::Proposition::equality(boolean, unknown, value);
            auto stated = by_arithmetic(test);
            // SPEC: CXXTYPE-011, EQ-007. A promoted Boolean comparison
            // can be decided by the sign of a quotient difference. Its
            // truth is still needed before the Boolean is substituted.
            if (!stated && operation->type == k::kMathInteger && k::is_comparison(operation->op) &&
                definitional(k::instantiate(*motive, value))) {
                stated = by_product_cancellation(test);
                if (!stated)
                    stated = by_division_order(test);
            }
            if (!stated && holds && !induction_at_ && operation->op == k::PrimOp::MulFits) {
                const auto known = facts();
                stated = nonlinear_evidence(refuter_, binders_, *known, test);
                if (!stated) {
                    stated = quotient_evidence(refuter_, binders_, *known, test);
                }
            }
            if (stated) {
                return valued(holds, std::move(stated));
            }
        }
    }
    auto when_true = under_premise(k::predicate(unknown, true), [&] { return valued(true); });
    auto when_false =
        when_true ? under_premise(k::predicate(unknown, false), [&] { return valued(false); }) : std::nullopt;
    if (!when_true || !when_false) {
        return std::nullopt;
    }
    return k::ProofTerm::conditional_elimination(boolean, unknown, k::Term::literal(k::kBoolean, 1),
                                                 k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),
                                                 std::move(*when_true), std::move(*when_false));
}

// The search as a case analysis on a comparison or a selection uses it.
BooleanSearch Prover::boolean_search() {
    return BooleanSearch{
        [this] { return premises_in_scope(); },
        [this](k::Proposition premise, const auto& body) { return under_premise(std::move(premise), body); },
        [this](const k::Proposition& next) { return prove(next); },
        [this](const k::Proposition& next) { return by_arithmetic(next); }, !rewriting_ || decided_first_};
}

// Evidence for `goal` from an implication in scope, a premise, a side of
// one or the conclusion of one whose premise is in scope, whose own
// premise is not in scope as stated but is proven here: a callee's
// `(s == closed && e != button) -> r == closed`, called where `s == closed`
// is supposed and `e` is `timeout`, or its `o.has_value() -> (t >= v ->
// *o == v)`, called with `t` and `v` equal where the path has shown the
// value held. Its conclusion is then supposed for the goal, and the kernel
// checks both steps of that cut. An implication being used this way is not
// used again inside the proof of its own premise or under its conclusion.
// A failed attempt gives back the case and selection splits it spent;
// `kMaxImpliedPremises` bounds it.
std::optional<k::ProofTerm> Prover::by_implied_premise(const k::Proposition& goal) {
    const ScopeFound found = scope();
    const Scope& available = *found.available;
    const std::vector<k::ArithmeticFact>& known = *found.facts;
    std::vector<bool> decided(available.size(), false);
    for (const bool searched : {false, true}) {
        for (std::size_t index = 0; index < available.size(); ++index) {
            const k::Proposition& proposition = available[index].proposition;
            const auto* implication = std::get_if<k::Implies>(&proposition.node);
            // In the decided-first pass, only an implication concluding that
            // two terms the goal names are equal is tried; the passes before
            // tried every one.
            if (implication == nullptr || (decided_first_ && !bridges(proposition, goal)) || decided[index] ||
                std::ranges::contains(implying_, proposition) || std::ranges::any_of(available, [&](const auto& entry) {
                    return entry.proposition == *implication->premise;
                })) {
                continue;
            }
            std::optional<k::ProofTerm> premise;
            if (!searched) {
                premise = by_arithmetic_alone(*implication->premise, known);
                if (!premise) {
                    continue;
                }
                decided[index] = true;
            }
            if (++implied_premises_ > kMaxImpliedPremises) {
                return std::nullopt;
            }
            const Splits spent = splits_;
            const std::size_t selections = selection_splits_;
            implying_.push_back(proposition);
            if (searched) {
                premise = without_cases(boolean_budget_, [&] { return prove(*implication->premise); });
            }
            std::optional<k::ProofTerm> body;
            if (premise) {
                body = under_premise(*implication->conclusion, [&] { return prove(goal); });
            }
            implying_.pop_back();
            if (!premise || !body) {
                splits_ = spent;
                selection_splits_ = selections;
                continue;
            }
            return k::ProofTerm::implication_elimination(
                k::Proposition::implication(*implication->conclusion, goal), std::move(*body),
                k::ProofTerm::implication_elimination(proposition, evidence_of(available, index), std::move(*premise)));
        }
    }
    return std::nullopt;
}

// Evidence for `goal` by arithmetic alone, a conjunction side by side.
std::optional<k::ProofTerm> Prover::by_arithmetic_alone(const k::Proposition& goal,
                                                        const std::vector<k::ArithmeticFact>& known) const {
    if (const auto* conjunction = std::get_if<k::And>(&goal.node)) {
        auto left = by_arithmetic_alone(*conjunction->left, known);
        auto right = left ? by_arithmetic_alone(*conjunction->right, known) : std::nullopt;
        if (!right)
            return std::nullopt;
        return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
    }
    return by_arithmetic(goal, known);
}

bool Prover::reads_at(const k::Term& term, const k::Term& index) {
    if (const auto* element = std::get_if<k::Element>(&term.node))
        return element->arguments.size() == 2 && element->arguments[1] == index;
    if (const auto* op = std::get_if<k::Prim>(&term.node))
        return std::ranges::any_of(op->arguments, [&](const auto& arg) { return reads_at(arg, index); });
    return false;
}

// SPEC: EQ-007, PROOF-002. In a conditional update the index test
// can also determine the keys of other reads. Transport the entire
// equality arm before splitting any guards on those reads. The
// disequality arm still has to prove the other value at the original key.
std::optional<k::ProofTerm> Prover::by_index_equality(const k::Proposition& goal) {
    if (splits_.cases >= kMaxCaseSplits || !std::holds_alternative<k::Eq>(goal.node) ||
        proposition_size(goal, 513) > 512)
        return std::nullopt;
    for (const auto& selection : decidable_selections(goal)) {
        const auto& operation = std::get<k::Prim>(selection.node);
        const auto& condition = operation.arguments[0];
        const auto* test = std::get_if<k::Prim>(&condition.node);
        if (!test || test->type != k::kMathInteger || test->arguments.size() != 2 ||
            (test->op != k::PrimOp::Equal && test->op != k::PrimOp::NotEqual))
            continue;
        const bool same = test->op == k::PrimOp::Equal;
        const auto& left = test->arguments[0];
        const auto& right = test->arguments[1];
        auto motive = obligations::rewrite_context(goal, selection);
        if (left == right || !motive || !can_instantiate(*motive, operation.arguments[1]) ||
            !can_instantiate(*motive, operation.arguments[2]))
            continue;
        const auto child = k::instantiate(*motive, operation.arguments[same ? 1 : 2]);
        const auto& eq = std::get<k::Eq>(child.node);
        const bool reverse = !reads_at(eq.lhs, left) && !reads_at(eq.rhs, left);
        if (reverse && !reads_at(eq.lhs, right) && !reads_at(eq.rhs, right))
            continue;
        const auto& source = reverse ? right : left;
        const auto& target = reverse ? left : right;
        auto context = obligations::rewrite_context(child, source);
        if (!context || !can_instantiate(*context, target))
            continue;
        ++splits_.cases;
        auto equal = under_premise(k::predicate(condition, same), [&]() -> std::optional<k::ProofTerm> {
            const k::Type type{test->type};
            auto assumption = k::ProofTerm::hypothesis(k::HypothesisIndex{0});
            if (reverse) {
                auto symmetry = k::Proposition::equality(type, k::shift(right, 1), k::Term::variable(k::VarIndex{0}));
                assumption = k::ProofTerm::equality_elimination(type, left, right, std::move(symmetry),
                                                                std::move(assumption), k::ProofTerm::reflexivity());
            }
            if (auto guarded = by_guarded_read(child, source, target, assumption))
                return guarded;
            auto proof = prove(k::instantiate(*context, target));
            if (!proof)
                return std::nullopt;
            return k::ProofTerm::equality_elimination(type, source, target, std::move(*context), std::move(assumption),
                                                      std::move(*proof));
        });
        if (!equal)
            return std::nullopt;
        auto different = under_premise(k::predicate(condition, !same), [&] {
            auto other = k::instantiate(*motive, operation.arguments[same ? 2 : 1]);
            // The same update may also occur in a premise. Eliminate
            // it there while the key comparison is still in scope.
            if (auto conditional = by_premise_selection(other, false, &selection))
                return conditional;
            return prove(other);
        });
        if (!different)
            return std::nullopt;
        if (!same)
            std::swap(equal, different);
        return k::ProofTerm::conditional_elimination(k::Type{operation.type}, condition, operation.arguments[1],
                                                     operation.arguments[2], std::move(*motive), std::move(*equal),
                                                     std::move(*different));
    }
    return std::nullopt;
}

// Evidence for `goal` by taking cases on a selection a premise states
// something about: a route taken where `any`, for `any = x > 0 ? true :
// y > 0`, supposes `(x > 0 ? true : y > 0) == true`, which says something
// of `x` and `y` only case by case. Each branch supposes the condition's outcome
// and the premise with that branch's value in place of the selection,
// and the kernel derives `premise -> goal` from the motive itself.
//
// A caller that just split on a shared selection can request the
// identical term. A failed attempt gives back the case splits it spent.
std::optional<k::ProofTerm> Prover::by_premise_selection(const k::Proposition& goal, bool latest_only,
                                                         const k::Term* shared) {
    const std::size_t stop = latest_only && !premises_.empty() ? premises_.size() - 1 : 0;
    for (std::size_t index = premises_.size(); index > stop; --index) {
        if (premises_[index - 1].selected || premises_[index - 1].restated) {
            continue;
        }
        const auto premise = k::shift(premises_[index - 1].proposition,
                                      static_cast<std::uint32_t>(binders_.size() - premises_[index - 1].binders));
        const auto* equality = std::get_if<k::Eq>(&premise.node);
        if (!equality)
            continue;
        auto selection =
            observations_ ? outermost_selection(premise) : first_selection(*equality, rewriting_ || decided_first_);
        if (shared) {
            selection = *shared;
        } else if (selection && observations_ && decided_first_ && instance_rounds_ != 0) {
            // Decide inner comparisons first, but keep a compound
            // equality intact when its operands contain table reads.
            auto choices = decidable_selections(premise);
            if (!choices.empty() &&
                std::holds_alternative<k::Prim>(std::get<k::Prim>(choices.front().node).arguments[0].node))
                selection = choices.front();
        }
        if (!selection) {
            continue;
        }
        auto stated = obligations::rewrite_context(premise, *selection);
        if (!stated) {
            continue;
        }
        if (++selection_splits_ > kMaxSelectionSplits) {
            return std::nullopt;
        }
        const auto& branch = std::get<k::Prim>(selection->node);
        const auto arm = [&](bool taken) {
            return under_premise(k::predicate(branch.arguments[0], taken), [&] {
                if (observations_ && decided_first_ && instance_rounds_ != 0 && !taken) {
                    if (auto contradiction = guard_conflict(branch.arguments[0]))
                        return contradiction;
                }
                return under_premise(k::instantiate(*stated, branch.arguments[taken ? 1 : 2]),
                                     [&] { return prove(goal); });
            });
        };
        const Splits spent = splits_;
        premises_[index - 1].selected = true;
        auto when_true = arm(true);
        auto when_false = when_true ? arm(false) : std::nullopt;
        premises_[index - 1].selected = false;
        if (!when_true || !when_false) {
            splits_ = spent;
            continue;
        }
        auto cases = k::ProofTerm::conditional_elimination(
            k::Type{branch.type}, branch.arguments[0], branch.arguments[1], branch.arguments[2],
            k::Proposition::implication(*stated, k::shift(goal, 1)), std::move(*when_true), std::move(*when_false));
        return k::ProofTerm::implication_elimination(
            k::Proposition::implication(premise, goal), std::move(cases),
            k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises_.size() - index)}));
    }
    return std::nullopt;
}

// A conditional inside a derived fact can lead back to the comparisons
// used to establish it. Give the comparisons in scope their own cases
// before spending the remaining selection budget on derived facts.
std::optional<k::ProofTerm> Prover::by_derived_selection(const k::Proposition& goal, const k::Term* index) {
    if (selection_splits_ >= kMaxSelectionSplits)
        return std::nullopt;

    // SPEC: DEP-006, DEP-007, REFINE-007. A membership may be a conjunct
    // of a checked result, with a choice inside its symbolic index. Restate
    // one equality at the current binder depth, using the evidence that
    // actually reached it. The cut is discharged outside the two branches.
    const auto known = facts();
    std::optional<std::vector<k::Proposition>> standing;
    for (const auto& fact : *known) {
        if (selection_splits_ >= kMaxSelectionSplits || refuter_.given_up())
            break;
        const auto* eq = std::get_if<k::Eq>(&fact.proposition.node);
        if (!eq)
            continue;
        const bool direct = concludes_with_selection(fact.proposition);
        auto exposed = direct ? std::optional{fact.proposition} : normalized_selection(context_, *eq);
        if (!exposed)
            continue;
        if (index) {
            // A cut on the guarded value can decide a restated fact.
            // Revisit only premises with a read at this very index.
            if (!reads_at(eq->lhs, *index) && !reads_at(eq->rhs, *index))
                continue;
        } else {
            if (!standing)
                standing = premises_in_scope();
            if (std::ranges::contains(*standing, *exposed))
                continue;
        }
        auto cases = under_premise(*exposed, [&] { return by_premise_selection(goal, true); });
        if (!cases)
            continue;
        auto evidence = *fact.evidence;
        if (!direct)
            evidence = obligations::convert_equality(*eq, std::get<k::Eq>(exposed->node), std::move(evidence));
        return k::ProofTerm::implication_elimination(k::Proposition::implication(std::move(*exposed), goal),
                                                     std::move(*cases), std::move(evidence));
    }
    return std::nullopt;
}

} // namespace cppl::automation::detail

namespace cppl::automation {
using detail::Prover;
namespace k = kernel;

std::optional<kernel::ProofTerm> observation_evidence(Refuter& refuter, const kernel::Proposition& goal) {
    const auto* binder = std::get_if<kernel::Forall>(&goal.node);
    if (!binder || (!binder->binder.is_value() && binder->binder != k::Type{k::kMathInteger}))
        return std::nullopt;
    // Keep distinct budgets for deciding outer guards, using a
    // comparison as a case split, and specializing without rewriting.
    // All three share the refuter's global work bound.
    Prover first(refuter, true, true);
    if (auto proof = first.prove_observations(goal))
        return proof;
    Prover second(refuter, true, false);
    if (auto proof = second.prove_observations(goal))
        return proof;
    Prover prover(refuter, false, false);
    return prover.prove_observations(goal);
}

std::optional<kernel::ProofTerm> arithmetic_evidence(Refuter& refuter, const kernel::Proposition& goal, bool rewriting,
                                                     bool decided_first) {
    Prover prover(refuter, rewriting, decided_first);
    return prover.prove(goal);
}

std::optional<kernel::ProofTerm> inductive_evidence(Refuter& refuter, const kernel::Proposition& goal) {
    // Only positive introductions give us a goal on which to use the
    // rule. Look through positive connectives and quantified conclusions,
    // never inside a supposed premise.
    constexpr std::size_t max_binders = 16;
    constexpr std::size_t max_candidates = 8;
    std::size_t remaining = 128;
    std::vector<std::size_t> candidates;
    const auto collect = [&](auto&& self, const kernel::Proposition& current, std::size_t depth) -> void {
        if (remaining == 0 || depth >= max_binders)
            return;
        --remaining;
        if (const auto* implication = std::get_if<kernel::Implies>(&current.node)) {
            self(self, *implication->conclusion, depth);
        } else if (const auto* both = std::get_if<kernel::And>(&current.node)) {
            self(self, *both->left, depth);
            self(self, *both->right, depth);
        } else if (const auto* either = std::get_if<kernel::Or>(&current.node)) {
            self(self, *either->left, depth);
            self(self, *either->right, depth);
        } else if (const auto* some = std::get_if<kernel::Exists>(&current.node)) {
            // EXISTS-004. Instantiation removes this binder before proving
            // the body, so the depth of a later induction target is unchanged.
            self(self, *some->body, depth);
        } else if (const auto* quantified = std::get_if<kernel::Forall>(&current.node)) {
            if (quantified->binder.is_integer() && !std::ranges::contains(candidates, depth) &&
                kernel::induction_motive(quantified->binder.integer_type(), *quantified->body))
                candidates.push_back(depth);
            self(self, *quantified->body, depth + 1);
        }
    };
    collect(collect, goal, 0);
    std::ranges::sort(candidates);
    // Alternate from both ends of the introduction spine: a large prefix
    // of unrelated parameters must not starve the innermost induction target.
    // Each attempt still has its own hard proof-search budget, and the total
    // number of attempts is bounded independently of the size of the goal.
    for (std::size_t i = 0; i < std::min(max_candidates, candidates.size()); ++i) {
        const auto position = i % 2 == 0 ? i / 2 : candidates.size() - 1 - i / 2;
        for (const bool rewriting : {false, true}) {
            if (refuter.given_up()) {
                return std::nullopt;
            }
            Prover prover(refuter, rewriting, false, candidates[position]);
            auto candidate = prover.prove(goal);
            if (candidate && kernel::check(refuter.context(), goal, *candidate, kernel::CoreLimits{}))
                return candidate;
        }
    }
    return std::nullopt;
}

} // namespace cppl::automation
