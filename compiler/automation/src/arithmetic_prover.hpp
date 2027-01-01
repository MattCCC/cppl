#pragma once

#include "boolean_cases.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "decided_cases.hpp"
#include "evidence_size.hpp"
#include "float_rows.hpp"
#include "nonlinear.hpp"
#include "refuter.hpp"
#include "scope.hpp"

#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::automation::detail {

namespace k = kernel;
using Wide = k::Wide;

constexpr std::size_t kMaxRewrites = 32;
constexpr std::size_t kMaxDerivations = 48;
// Case analyses one proof search may open. Each one doubles the work below it,
// so the bound keeps a failing search from growing without end.
constexpr std::size_t kMaxCaseSplits = 24;
// Interval partitions for operands and existential selectors combined.
constexpr std::size_t kMaxOperandBranches = 128;
// Case analyses on a selection among a shift's counts, one per condition and
// at most one per count below the width the counted type reaches, so they are
// bounded apart from the splits above, which they would exhaust.
constexpr std::size_t kMaxCountSplits = 128;
// Case analyses on a selection a premise states something about, which are
// attempted only where nothing else closed a goal, so each one is bounded on
// its own and does not draw on the splits above.
constexpr std::size_t kMaxSelectionSplits = 16;
// Implications in scope whose premise is proven rather than found, which are
// likewise attempted only where nothing else closed a goal.
constexpr std::size_t kMaxImpliedPremises = 16;

// The booleans a goal may mention to be settled by each of their values.
constexpr std::size_t kMaxBooleanValues = 3;

// The eliminations a fact's evidence takes before the fact is restated as a
// premise of its own ahead of a conjunction's split (`Prover::restating`).
// Lowering this restates more facts, never more than are in scope.
constexpr std::size_t kRestatedEliminations = 4;
// Witnesses one proof search may try for existential goals, each by proving
// the goal's instance at it, so a search for one that does not exist ends.
constexpr std::size_t kMaxWitnessAttempts = 48;
// Sides of conjunctions one proof search gives back what their case analyses
// on comparisons spent, those opened and the premises restated
// (`Prover::prove`), so each such claim is searched within the bounds it has
// on its own, and those analyses spend at most this many times their bounds
// in all.
constexpr std::size_t kMaxCasesGivenBack = 16;

struct Premise {
    k::Proposition proposition;
    std::size_t binders = 0;
    // The disjunctions of this premise already being taken cases on, by their
    // position among its disjunctive leaves. Its hypothesis stays where it is,
    // so the indices of the others do not move, but the analysis does not open
    // one of them a second time.
    std::vector<std::size_t> opened = {};
    // Whether the selection this premise states something about is already
    // being taken cases on.
    bool selected = false;
    // The existentials of this premise already being opened, by their position
    // among its existential leaves, exactly as `opened` records disjunctions.
    std::vector<std::size_t> witnessed = {};
    // Whether this premise restates a fact already in scope (`restating`),
    // which offers it to arithmetic as a hypothesis and to nothing else.
    bool restated = false;
    // Which push put this premise in scope (`Prover::scope`).
    std::uint64_t stamp = 0;
    // The nodes it holds (`evidence_size.hpp`).
    std::size_t nodes = 0;
};

// What `Prover::scope` found under the premises up to the one `stamp` names. A
// copy held keeps it past a search below that finds the scope anew.
struct ScopeFound {
    std::uint64_t stamp = 0;
    std::size_t binders = 0;
    std::shared_ptr<const std::vector<k::Proposition>> stated;
    std::shared_ptr<const Scope> available;
    std::shared_ptr<const std::vector<k::ArithmeticFact>> facts;
};

// An equality usable for rewriting, with its evidence at the leaf.
struct Equality {
    k::Type type;
    k::Term lhs;
    k::Term rhs;
    k::ProofTerm evidence;
};

struct Rewrite {
    Equality equality;
    k::Proposition motive;
};

// An instance of a premise in scope, with its evidence at the leaf.
struct GroundInstance {
    k::Proposition proposition;
    k::ProofTerm evidence;
};

class Prover {
  public:
    Prover(Refuter& refuter, bool rewriting, bool decided_first, std::optional<std::size_t> induction_at = std::nullopt)
        : refuter_(refuter),
          context_(refuter.context()),
          rewriting_(rewriting),
          decided_first_(decided_first),
          induction_at_(induction_at) {}

    std::optional<k::ProofTerm> prove(const k::Proposition& goal);

    std::optional<k::ProofTerm> prove_observations(const k::Proposition& goal);

    std::optional<k::ProofTerm> solve_bitvectors(const k::Proposition& goal);

    std::optional<k::ProofTerm> solve_smt(const k::Proposition& goal);

  private:
    std::optional<k::ProofTerm> by_smt(const k::Proposition& goal, unsigned depth);

    std::optional<k::ProofTerm> search(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_derived_structure(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_quantified_premise(const k::Proposition& goal);

    std::optional<k::ProofTerm> specialize(const k::Proposition& goal, const k::Proposition& proposition,
                                           const k::ProofTerm& evidence, const std::vector<k::Proposition>& stated,
                                           unsigned depth, bool exact);

    std::optional<k::ProofTerm> by_product_order(const k::Proposition& goal);
    std::optional<k::ProofTerm> by_product_sign(const k::Proposition& goal);

    std::optional<k::ProofTerm> discharged(const k::Proposition& guard) const;

    std::optional<GroundInstance> instance_of(const k::Proposition& proposition, k::ProofTerm evidence,
                                              const std::vector<k::Term>& arguments);

    std::vector<GroundInstance> ground_instances(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_ground_instances(const k::Proposition& goal, const k::Term* cursor = nullptr);

    std::optional<k::ProofTerm> by_operand_cases(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_zero_factor(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_product_cancellation(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_prefix_induction(const k::Proposition& goal);

    std::optional<k::ProofTerm> prove_prefix(const k::Proposition& goal, const k::Term& end);

    using Branch = std::function<std::optional<k::ProofTerm>()>;
    static constexpr std::size_t kMaxDivisionGaps = 16;
    std::optional<k::ProofTerm> prove_gap(const k::Proposition& goal, const k::Term& divisor, const k::Term& gap,
                                          EvidenceBudget& kept);
    std::optional<k::ProofTerm> equal_by_gap(const k::Proposition& goal, const k::Term& gap);
    std::optional<k::ProofTerm> with_equality(const k::Proposition& goal, std::optional<GroundInstance> fact,
                                              const Branch& use, EvidenceBudget& kept);
    std::optional<k::ProofTerm> by_division_order(const k::Proposition& goal);
    std::optional<k::ProofTerm> by_division_signs(const k::Proposition& goal, const std::vector<k::Term>& quotients,
                                                  EvidenceBudget& kept);
    std::optional<k::ProofTerm> by_reduced_quotient(const k::Proposition& goal);
    std::optional<k::ProofTerm> compose_divisions(const k::Proposition& goal, const std::vector<k::Term>& quotients,
                                                  EvidenceBudget& kept);
    std::optional<GroundInstance> exact_divisor_bound(const k::Term& q, EvidenceBudget& kept);
    std::optional<GroundInstance> scaled_zero(const k::Term& value, const k::Term& factor);
    std::optional<GroundInstance> quotient_sign(const k::Term& q, EvidenceBudget& kept);
    std::optional<k::ProofTerm> with_scaled_division(const k::Proposition& goal, const k::Term& q, const k::Term& c,
                                                     const Branch& use, EvidenceBudget& kept);
    std::optional<GroundInstance> remainder_multiple(const k::Eq& eq, const std::vector<k::Term>& quotients);
    std::optional<k::ProofTerm> branches(const k::Proposition& goal, const k::Term& condition, const Branch& yes,
                                         const Branch& no);
    std::optional<k::ProofTerm> by_interval(const k::Proposition& goal, const OperandRange& range, EvidenceBudget& kept,
                                            std::size_t max_branches);
    std::optional<k::ProofTerm> by_bitvectors(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_fixed_count(const k::Proposition& goal, const k::Term& count);

    std::shared_ptr<const std::vector<k::ArithmeticFact>> facts() const;

    const ScopeFound& scope() const;

    [[nodiscard]] std::shared_ptr<const std::vector<k::Proposition>> stated_premises() const;

    std::optional<k::ArithmeticFact> restating() const;

    std::optional<k::ProofTerm> by_premise_cases(const k::Proposition& goal);

    std::optional<std::optional<k::ProofTerm>> by_premise_witness(const k::Proposition& goal);
    std::optional<k::ProofTerm> by_finite_support(const k::Proposition& goal);
    std::optional<GroundInstance> integer_table_bound(const k::Term& table, const k::Type& channel,
                                                      const k::Term& length);

    std::optional<k::ProofTerm> by_assumption(const k::Proposition& goal) const;

    [[nodiscard]] std::vector<k::Proposition> premises_in_scope() const;

    std::optional<k::ProofTerm> by_witness(const k::Exists& existential);
    std::optional<k::ProofTerm> by_distinct_witness(const k::Exists& existential);
    std::optional<k::ProofTerm> by_alternative_witness(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_conditional(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_implied_or_selection(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_boolean_values(const k::Proposition& goal);

    BooleanSearch boolean_search();

    std::optional<k::ProofTerm> by_implied_premise(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_refuted_premise(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_first_difference(const k::Proposition& goal);

    std::optional<k::ProofTerm> indexed_fact(const k::Proposition& goal, bool split, unsigned depth = 0);

    std::optional<k::ProofTerm> by_arithmetic_alone(const k::Proposition& goal,
                                                    const std::vector<k::ArithmeticFact>& known) const;

    std::optional<k::ProofTerm> by_premise_selection(const k::Proposition& goal, bool latest_only = false,
                                                     const k::Term* shared = nullptr);
    static bool reads_at(const k::Term& term, const k::Term& index);
    std::optional<k::ProofTerm> by_opposed_reads(const k::Term& left, const k::Term& right);
    std::optional<k::ProofTerm> by_index_equality(const k::Proposition& goal);
    std::optional<k::ProofTerm> by_distinct_indices(const k::Proposition& goal);
    std::optional<k::ProofTerm> by_known_point(const k::Proposition& goal);
    std::optional<k::ProofTerm> guard_conflict(const k::Term& condition);
    std::optional<k::ProofTerm> by_equal_guard(const k::Term& condition);
    std::optional<k::ProofTerm> by_observed_guard(const k::Term& condition);
    std::optional<k::ProofTerm> by_guarded_read(const k::Proposition& goal, const k::Term& source,
                                                const k::Term& target, const k::ProofTerm& equality);
    std::optional<k::ProofTerm> by_derived_selection(const k::Proposition& goal, const k::Term* index = nullptr);
    std::optional<k::ProofTerm> by_overflow_premise(const k::Proposition& goal);

    // Runs `body` with `premise` in scope, and wraps what it returns in the
    // introduction that puts the premise there. The premise is recorded at the
    // current binder depth, so the hypothesis indices the leaves use match the
    // introductions the proof term actually has.
    template <typename Body>
    std::optional<k::ProofTerm> under_premise(k::Proposition premise, Body&& body, bool restated = false) {
        premises_.push_back(Premise{std::move(premise), binders_.size()});
        premises_.back().restated = restated;
        premises_.back().stamp = ++stamps_;
        premises_.back().nodes = proposition_size(premises_.back().proposition, kMaxSearchedNodes);
        auto proof = std::forward<Body>(body)();
        premise = std::move(premises_.back().proposition);
        premises_.pop_back();
        if (!proof) {
            return std::nullopt;
        }
        return k::ProofTerm::implication_introduction(std::move(premise), std::move(*proof));
    }

    std::optional<k::ProofTerm> by_disjunction(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_arithmetic(const k::Proposition& goal) const;

    std::optional<k::ProofTerm> by_arithmetic(const k::Proposition& goal,
                                              const std::vector<k::ArithmeticFact>& known) const;

    std::optional<k::ProofTerm> refuted(const std::vector<k::ArithmeticFact>& known, const std::vector<bool>& chosen,
                                        const k::Proposition& goal) const;

    bool definitional(const k::Proposition& goal) const;

    k::Type type_of_variable(std::uint32_t index) const;

    std::optional<k::ProofTerm> rewrite_then_close(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_decided_premises(const k::Proposition& goal);

    std::optional<k::ProofTerm> by_valued_premises(const k::Proposition& goal);

    FloatSearch float_search();

    bool can_instantiate(const k::Proposition& body, const k::Term& argument);
    bool rewrite(k::Proposition& current, const std::vector<Equality>& known, std::vector<Rewrite>& steps);

    std::vector<Equality> converted_values(const std::vector<k::ArithmeticFact>& known) const;

    std::vector<Equality> derive(const k::Proposition& current, const std::vector<Equality>& known,
                                 std::size_t& derivations) const;

    Refuter& refuter_;
    const k::Context& context_;
    bool rewriting_;
    bool observations_ = false;
    // Whether a selection the premises decide is taken cases on before any
    // other (decided_cases.hpp).
    bool decided_first_;
    std::optional<std::size_t> induction_at_;
    std::size_t induction_roots_ = 0;
    unsigned induction_active_ = 0;
    std::size_t induction_floor_ = 0;
    std::size_t induction_nested_attempts_ = 0;
    std::size_t search_steps_ = 0;
    std::size_t substitution_nodes_left_ = 65536;
    unsigned search_depth_ = 0;
    std::size_t product_splits_ = 0;
    std::size_t product_open_ = 0;
    std::size_t operand_branches_ = 0;
    std::size_t cancellation_attempts_ = 0;
    std::size_t division_gaps_ = 0;
    bool bitvector_search_ = false;
    struct SmtBudget {
        std::size_t branches = 128;
        std::size_t queries = 512;
        EvidenceBudget evidence{kMaxStepEvidence};
    };
    std::optional<SmtBudget> smt_;
    std::size_t operand_depth_ = 0;
    std::size_t quantified_attempts_ = 0;
    std::size_t quantified_open_ = 0;
    std::size_t instance_rounds_ = 0;
    std::size_t instance_searches_ = 0;
    std::size_t instanced_goals_ = 0;
    std::size_t existential_attempts_ = 0;
    std::size_t existential_open_ = 0;
    DecidedBudget decided_;
    std::vector<k::Type> binders_;
    std::vector<Premise> premises_;
    std::uint64_t stamps_ = 0;
    mutable ScopeFound scope_;
    // Case analyses opened, and those on a selection among counts apart.
    struct Splits {
        std::size_t cases = 0;
        std::size_t counts = 0;
    } splits_;
    // The counts whose selections are being taken cases on (selections.hpp).
    std::vector<k::Term> counting_;
    std::size_t selection_splits_ = 0;
    std::size_t overflow_expansions_ = 0;
    std::size_t implied_premises_ = 0;
    std::size_t witness_attempts_ = 0;
    std::size_t cases_given_back_ = 0;
    // How many searches the current goal is inside (`prove`).
    std::size_t searching_ = 0;
    // Of those, how many are trying a disjunct or an existential witness
    // during the induction pass. Neither introduces an arbitrary binder.
    std::size_t introductions_open_ = 0;
    std::vector<k::Proposition> implying_;
    // Rewritten goals currently being split, at their own binder depths.
    std::vector<std::pair<std::size_t, k::Proposition>> splitting_rewrites_;
    BooleanBudget boolean_budget_;
    FloatBudget float_budget_;
};

} // namespace cppl::automation::detail
