#include "tables.hpp"

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "scope.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <iterator>
#include <optional>
#include <ranges>
#include <set>
#include <span>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// Values one table may name: each is a case taken in a chain, so a longer table
// costs a longer chain, not a wider one.
constexpr std::size_t kMaxTableValues = 32;
// Analyses one proof search may begin. Each runs one chain; one that fails
// stops at its first case not closed.
constexpr std::size_t kMaxTableAnalyses = 32;
// Parts of connected premises one analysis decides, each a doubling of its
// cases, and the analyses one proof search may begin.
constexpr std::size_t kMaxConnectedParts = 4;
constexpr std::size_t kMaxConnectedAnalyses = 8;

// The premises in scope, the newest first, so a side `under_sides` supposed is
// reached by its own hypothesis before the conjunction it was taken from.
Scope in_scope(const BooleanSearch& search) {
    const std::vector<k::Proposition> premises = search.premises();
    Scope available;
    for (std::size_t index = premises.size(); index > 0; --index) {
        offer_sides(InScope{premises[index - 1], static_cast<std::uint32_t>(premises.size() - index)}, available);
    }
    return available;
}

// `available` with the sides of the conclusion of each implication among its
// entries whose premise is one of them as stated, as arithmetic concludes them
// in its own scope.
Scope concluded(Scope available) {
    const std::size_t stated = available.size();
    for (std::size_t index = 0; index < stated; ++index) {
        const auto* implication = std::get_if<k::Implies>(&available[index].proposition.node);
        if (implication == nullptr) {
            continue;
        }
        const auto premise = std::ranges::find(available, *implication->premise, &InScope::proposition);
        if (premise == available.end()) {
            continue;
        }
        const auto proven = static_cast<std::size_t>(premise - available.begin());
        k::Proposition conclusion = *implication->conclusion;
        offer_sides(InScope{std::move(conclusion), 0, index, false, proven}, available);
    }
    return available;
}

// `goal` by `body`, under both sides of each conjunction in scope at the
// positions `pending`, taken from its back, supposed on their own, and so on down
// each side that is a conjunction itself. Each level restates only its own
// conjunction, once; a fact reached through conjunction elimination instead
// restates every conjunction above it at each use, which for an invariant of
// twenty clauses in a table's every case outgrows what evidence may hold.
std::optional<k::ProofTerm> under_sides(const BooleanSearch& search, const k::Proposition& goal,
                                        std::vector<std::size_t> pending,
                                        const std::function<std::optional<k::ProofTerm>()>& body) {
    if (pending.empty()) {
        return body();
    }
    const std::size_t position = pending.back();
    pending.pop_back();
    const std::vector<k::Proposition> premises = search.premises();
    const k::Proposition& conjunction = premises[position];
    const auto& sides = std::get<k::And>(conjunction.node);
    if (std::holds_alternative<k::And>(sides.left->node)) {
        pending.push_back(premises.size());
    }
    if (std::holds_alternative<k::And>(sides.right->node)) {
        pending.push_back(premises.size() + 1);
    }
    auto inner = search.supposing(*sides.left, [&] {
        return search.supposing(*sides.right, [&] { return under_sides(search, goal, pending, body); });
    });
    if (!inner) {
        return std::nullopt;
    }
    const k::ProofTerm hypothesis =
        k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises.size() - 1 - position)});
    const k::Proposition then_goal = k::Proposition::implication(*sides.right, goal);
    k::ProofTerm left =
        k::ProofTerm::implication_elimination(k::Proposition::implication(*sides.left, then_goal), std::move(*inner),
                                              k::ProofTerm::conjunction_elimination(conjunction, hypothesis, false));
    return k::ProofTerm::implication_elimination(then_goal, std::move(left),
                                                 k::ProofTerm::conjunction_elimination(conjunction, hypothesis, true));
}

// What a guard states of its subject and one literal: that `subject == at`, or
// `subject <= at`, holds or fails.
struct Bound {
    bool equality = true;
    k::Wide at = 0;
    bool holds = true;
};

// Where a proposition states one term lies among literals: every bound of it.
struct Guard {
    k::IntType type;
    k::Term subject;
    std::vector<Bound> bounds;
};

// `x == c` or `c == x` at an integer type.
std::optional<Guard> literal_equality(const k::Proposition& proposition) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return std::nullopt;
    }
    const auto* right = std::get_if<k::Literal>(&equality->rhs.node);
    const auto* left = std::get_if<k::Literal>(&equality->lhs.node);
    if ((right == nullptr) == (left == nullptr)) {
        return std::nullopt;
    }
    return Guard{equality->type.integer_type(),
                 right != nullptr ? equality->lhs : equality->rhs,
                 {Bound{true, right != nullptr ? right->value : left->value, true}}};
}

// The comparison of a term with a literal `proposition` states the outcome of,
// `x < c`, `c <= x`, `x != c`, or their equality.
std::optional<Guard> literal_comparison(const k::Proposition& proposition) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr) {
        return std::nullopt;
    }
    const auto* outcome = std::get_if<k::Literal>(&equality->rhs.node);
    const auto* compared = std::get_if<k::Prim>(&equality->lhs.node);
    if (outcome == nullptr || compared == nullptr || !k::is_comparison(compared->op) ||
        compared->arguments.size() != 2) {
        return literal_equality(proposition);
    }
    const auto* left = std::get_if<k::Literal>(&compared->arguments[0].node);
    const auto* right = std::get_if<k::Literal>(&compared->arguments[1].node);
    if ((left == nullptr) == (right == nullptr)) {
        return std::nullopt;
    }
    const k::Wide value = right != nullptr ? right->value : left->value;
    const bool holds = outcome->value == 1;
    if (value <= -k::kUnboundedMagnitude || value >= k::kUnboundedMagnitude) {
        return std::nullopt;
    }
    const auto states = [&](Bound bound) {
        return Guard{compared->type, compared->arguments[right != nullptr ? 0 : 1], {bound}};
    };
    const bool subject_first = right != nullptr;
    switch (compared->op) {
        case k::PrimOp::Equal:
            return states(Bound{true, value, holds});
        case k::PrimOp::NotEqual:
            return states(Bound{true, value, !holds});
        case k::PrimOp::Less:
            return subject_first ? states(Bound{false, value - 1, holds}) : states(Bound{false, value, !holds});
        case k::PrimOp::LessEqual:
            return subject_first ? states(Bound{false, value, holds}) : states(Bound{false, value - 1, !holds});
        case k::PrimOp::Greater:
            return subject_first ? states(Bound{false, value, !holds}) : states(Bound{false, value - 1, holds});
        case k::PrimOp::GreaterEqual:
            return subject_first ? states(Bound{false, value - 1, !holds}) : states(Bound{false, value, holds});
        default:
            return std::nullopt;
    }
}

// The bounds a conjunction of comparisons of one subject with literals states,
// as `x >= 10 && x < 20` does.
std::optional<Guard> literal_range(const k::Proposition& proposition) {
    const auto* both = std::get_if<k::And>(&proposition.node);
    if (both == nullptr) {
        return literal_comparison(proposition);
    }
    std::optional<Guard> left = literal_range(*both->left);
    const std::optional<Guard> right = left ? literal_range(*both->right) : std::nullopt;
    if (!right || !(left->type == right->type) || !(left->subject == right->subject)) {
        return std::nullopt;
    }
    left->bounds.insert(left->bounds.end(), right->bounds.begin(), right->bounds.end());
    return left;
}

// The guard an implication is premised on: an equality with a literal, or,
// where `ranged`, any comparisons of one subject with literals.
std::optional<Guard> guarding(const k::Proposition& proposition, bool ranged) {
    const auto* implication = std::get_if<k::Implies>(&proposition.node);
    if (implication == nullptr) {
        return std::nullopt;
    }
    return ranged ? literal_range(*implication->premise) : literal_equality(*implication->premise);
}

bool holds_at(const Guard& guard, k::Wide value) {
    return std::ranges::all_of(guard.bounds, [&](const Bound& bound) {
        return (bound.equality ? value == bound.at : value <= bound.at) == bound.holds;
    });
}

// Adds every variable `proposition` mentions free, by its index at the depth
// `proposition` is stated at.
void variables_in(const k::Proposition& proposition, std::uint32_t depth, std::set<std::uint32_t>& found) {
    std::visit(
        [&](const auto& node) {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, k::Eq>) {
                std::set<std::uint32_t> mentioned;
                variables_of(node.lhs, mentioned);
                variables_of(node.rhs, mentioned);
                for (const std::uint32_t index : mentioned) {
                    if (index >= depth) {
                        found.insert(index - depth);
                    }
                }
            } else if constexpr (std::is_same_v<Node, k::Forall> || std::is_same_v<Node, k::Exists>) {
                variables_in(*node.body, depth + 1, found);
            } else if constexpr (std::is_same_v<Node, k::Implies>) {
                variables_in(*node.premise, depth, found);
                variables_in(*node.conclusion, depth, found);
            } else if constexpr (std::is_same_v<Node, k::And> || std::is_same_v<Node, k::Or>) {
                variables_in(*node.left, depth, found);
                variables_in(*node.right, depth, found);
            }
        },
        proposition.node);
}

bool share_a_variable(const std::set<std::uint32_t>& some, const std::set<std::uint32_t>& others) {
    return std::ranges::any_of(some, [&](std::uint32_t index) { return others.contains(index); });
}

// A subject implications in scope are premised on the values of, at least two
// values, smallest first, the variables their conclusions mention and the
// variables the subject mentions. Where `ranged`, the premises compare the
// subject with literals in any way, and the values are cuts: between two
// neighbours, and past the last, no premise changes its truth.
struct Table {
    k::IntType type;
    k::Term subject;
    bool ranged = false;
    bool compares = false;
    std::vector<k::Wide> values;
    std::set<std::uint32_t> stated;
    std::set<std::uint32_t> read;
};

void offer_value(Table& table, k::Wide value) {
    const k::Wide greatest = k::is_machine(table.type) ? k::maximum_value(table.type) : k::kUnboundedMagnitude;
    const bool cuts = !table.ranged || (k::is_representable(table.type, value) && value < greatest);
    if (cuts && !std::ranges::contains(table.values, value)) {
        table.values.push_back(value);
    }
}

// The guard of a case of `table`, an implication premised on its subject.
std::optional<Guard> case_of(const k::Proposition& proposition, const Table& table) {
    std::optional<Guard> found = guarding(proposition, table.ranged);
    if (!found || !(found->type == table.type) || !(found->subject == table.subject)) {
        return std::nullopt;
    }
    return found;
}

std::optional<Table> table_in(const Scope& available, bool ranged) {
    std::vector<Table> tables;
    for (const auto& entry : available) {
        const std::optional<Guard> found = guarding(entry.proposition, ranged);
        if (!found) {
            continue;
        }
        auto table = std::ranges::find_if(
            tables, [&](const Table& known) { return known.type == found->type && known.subject == found->subject; });
        if (table == tables.end()) {
            tables.push_back(Table{found->type, found->subject, ranged, false, {}, {}, {}});
            table = std::prev(tables.end());
        }
        for (const Bound& bound : found->bounds) {
            offer_value(*table, bound.at);
            table->compares = table->compares || !bound.equality || !bound.holds;
            if (ranged && bound.equality) {
                offer_value(*table, bound.at - 1);
            }
        }
    }
    for (Table& table : tables) {
        // Premises that only equate the subject are the cases of the table that is not ranged.
        if (ranged && !table.compares) {
            continue;
        }
        if (table.values.size() < 2 || table.values.size() > kMaxTableValues) {
            continue;
        }
        std::ranges::sort(table.values);
        for (const auto& entry : available) {
            if (case_of(entry.proposition, table)) {
                variables_in(*std::get<k::Implies>(entry.proposition.node).conclusion, 0, table.stated);
            }
        }
        // A goal that only compares a ranged table's subject is the shape of
        // one of its premises, attempted to use the case, and begins none.
        if (!ranged) {
            variables_of(table.subject, table.read);
        }
        return std::move(table);
    }
    return std::nullopt;
}

// Whether `proposition` or a side of it states a case of `table`.
bool states_a_case(const k::Proposition& proposition, const Table& table) {
    if (case_of(proposition, table)) {
        return true;
    }
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        return states_a_case(*conjunction->left, table) || states_a_case(*conjunction->right, table);
    }
    return false;
}

// `goal` by `body`, with the conclusion supposed of each implication in scope
// whose premise is in scope as stated and which states a case of `table`, as
// `n != 0 -> (d == 0 -> ...) && ...` does once `n != 0` is supposed: arithmetic
// concludes it in its own scope, but only a premise is taken apart side by
// side (`under_sides`) and offers its cases to a chain.
std::optional<k::ProofTerm> under_concluded(const BooleanSearch& search, const k::Proposition& goal, const Table& table,
                                            const std::function<std::optional<k::ProofTerm>()>& body) {
    const Scope available = in_scope(search);
    for (std::size_t index = 0; index < available.size(); ++index) {
        const k::Proposition& proposition = available[index].proposition;
        const auto* implication = std::get_if<k::Implies>(&proposition.node);
        if (implication == nullptr || !states_a_case(*implication->conclusion, table) ||
            std::ranges::contains(available, *implication->conclusion, &InScope::proposition)) {
            continue;
        }
        const auto premise = std::ranges::find(available, *implication->premise, &InScope::proposition);
        if (premise == available.end()) {
            continue;
        }
        auto inner =
            search.supposing(*implication->conclusion, [&] { return under_concluded(search, goal, table, body); });
        if (!inner) {
            return std::nullopt;
        }
        return k::ProofTerm::implication_elimination(
            k::Proposition::implication(*implication->conclusion, goal), std::move(*inner),
            k::ProofTerm::implication_elimination(
                proposition, evidence_of(available, index),
                evidence_of(available, static_cast<std::size_t>(premise - available.begin()))));
    }
    return body();
}

k::ProofTerm cases_on(const k::Term& condition, const k::Proposition& goal, k::ProofTerm when_true,
                      k::ProofTerm when_false) {
    return k::ProofTerm::conditional_elimination(k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1),
                                                 k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),
                                                 std::move(when_true), std::move(when_false));
}

// Evidence for `premise`, each side of its conjunctions and one side of its
// disjunctions by arithmetic.
std::optional<k::ProofTerm> established(const k::Proposition& premise, const BooleanSearch& search) {
    if (const auto* both = std::get_if<k::And>(&premise.node)) {
        auto left = established(*both->left, search);
        auto right = left ? established(*both->right, search) : std::nullopt;
        if (!right) {
            return std::nullopt;
        }
        return k::ProofTerm::conjunction_introduction(std::move(*left), std::move(*right));
    }
    if (const auto* either = std::get_if<k::Or>(&premise.node)) {
        if (auto left = established(*either->left, search)) {
            return k::ProofTerm::disjunction_introduction(std::move(*left), false);
        }
        auto right = established(*either->right, search);
        if (!right) {
            return std::nullopt;
        }
        return k::ProofTerm::disjunction_introduction(std::move(*right), true);
    }
    return search.arithmetic(premise);
}

// What implications in scope conclude, each with its evidence.
struct Conclusions {
    std::vector<k::Proposition> propositions;
    std::vector<k::ProofTerm> evidence;

    // Uses the implication at `index` of `available` where its premise is
    // established and its conclusion not there already.
    void use(const Scope& available, std::size_t index, const BooleanSearch& search) {
        const k::Proposition& proposition = available[index].proposition;
        const auto& implication = std::get<k::Implies>(proposition.node);
        if (std::ranges::contains(propositions, *implication.conclusion) ||
            std::ranges::contains(available, *implication.conclusion, &InScope::proposition)) {
            return;
        }
        std::optional<k::ProofTerm> premise = established(*implication.premise, search);
        if (!premise) {
            return;
        }
        propositions.push_back(*implication.conclusion);
        evidence.push_back(
            k::ProofTerm::implication_elimination(proposition, evidence_of(available, index), std::move(*premise)));
    }

    // `goal` with every conclusion supposed.
    std::optional<k::ProofTerm> prove(const k::Proposition& goal, const BooleanSearch& search) {
        std::optional<k::ProofTerm> body = under(propositions, goal, search);
        if (!body) {
            return std::nullopt;
        }
        // `body` proves `c1 -> (c2 -> ... goal)`; each conclusion's evidence
        // discharges the outermost premise in turn.
        k::ProofTerm proof = std::move(*body);
        for (std::size_t index = 0; index < propositions.size(); ++index) {
            proof = k::ProofTerm::implication_elimination(implied(std::span{propositions}.subspan(index), goal),
                                                          std::move(proof), std::move(evidence[index]));
        }
        return proof;
    }

  private:
    // `c1 -> (c2 -> ... goal)` for the conclusions `cs`.
    static k::Proposition implied(std::span<const k::Proposition> conclusions, const k::Proposition& goal) {
        k::Proposition result = goal;
        for (const k::Proposition& conclusion : std::views::reverse(conclusions)) {
            result = k::Proposition::implication(conclusion, std::move(result));
        }
        return result;
    }

    static std::optional<k::ProofTerm> under(std::span<const k::Proposition> conclusions, const k::Proposition& goal,
                                             const BooleanSearch& search) {
        if (conclusions.empty()) {
            return search.prove(goal);
        }
        return search.supposing(conclusions.front(), [&] { return under(conclusions.subspan(1), goal, search); });
    }
};

class Chain {
  public:
    Chain(const Table& table, const k::Proposition& goal, const BooleanSearch& search)
        : table_(table),
          goal_(goal),
          search_(search) {}

    // The goal where `subject <= values[index - 1]` is refuted for every value
    // before `index`.
    std::optional<k::ProofTerm> from(std::size_t index) const {
        if (index == table_.values.size()) {
            return at(table_.ranged ? std::optional{table_.values.back() + 1} : std::nullopt);
        }
        const k::Term condition = k::Term::primitive(
            k::PrimOp::LessEqual, table_.type, {table_.subject, k::Term::literal(table_.type, table_.values[index])});
        auto when_true = search_.supposing(k::predicate(condition, true), [&] { return at(table_.values[index]); });
        if (!when_true) {
            return std::nullopt;
        }
        auto when_false = search_.supposing(k::predicate(condition, false), [&] { return from(index + 1); });
        if (!when_false) {
            return std::nullopt;
        }
        return cases_on(condition, goal_, std::move(*when_true), std::move(*when_false));
    }

  private:
    // The goal where the subject is at most `value` and past every value
    // before it, or past all of them: the implications whose premises hold of
    // `value` are used where arithmetic proves their premise, each conclusion
    // supposed.
    std::optional<k::ProofTerm> at(std::optional<k::Wide> value) const {
        if (auto refuted = search_.arithmetic(k::Proposition::falsity())) {
            return k::ProofTerm::falsity_elimination(std::move(*refuted));
        }
        Conclusions conclusions;
        const Scope available = in_scope(search_);
        for (std::size_t index = 0; index < available.size(); ++index) {
            const std::optional<Guard> found = value ? case_of(available[index].proposition, table_) : std::nullopt;
            if (found && holds_at(*found, *value)) {
                conclusions.use(available, index, search_);
            }
        }
        return conclusions.prove(goal_, search_);
    }

    const Table& table_;
    const k::Proposition& goal_;
    const BooleanSearch& search_;
};

// Adds the booleans the parts of `premise`, connected by `&&` and `||`, state the
// outcome of: a comparison, or any other boolean compared with a literal.
void parts_of(const k::Proposition& premise, std::vector<k::Term>& found) {
    const auto both = [&](const k::Proposition& left, const k::Proposition& right) {
        parts_of(left, found);
        parts_of(right, found);
    };
    if (const auto* conjunction = std::get_if<k::And>(&premise.node)) {
        both(*conjunction->left, *conjunction->right);
    } else if (const auto* disjunction = std::get_if<k::Or>(&premise.node)) {
        both(*disjunction->left, *disjunction->right);
    } else if (const auto* equality = std::get_if<k::Eq>(&premise.node);
               equality != nullptr && equality->type.is_integer()) {
        std::optional<k::Term> condition;
        if (!(equality->type == k::Type{k::kBoolean})) {
            condition =
                k::Term::primitive(k::PrimOp::Equal, equality->type.integer_type(), {equality->lhs, equality->rhs});
        } else if (k::predicate(equality->lhs, true) == premise || k::predicate(equality->lhs, false) == premise) {
            condition = equality->lhs;
        }
        if (condition && !std::ranges::contains(found, *condition)) {
            found.push_back(std::move(*condition));
        }
    }
}

// The analysis `connected_case_split` describes: the parts it decides, in
// order.
class Connected {
  public:
    Connected(const k::Proposition& goal, const BooleanSearch& search) : goal_(goal), search_(search) {
        std::set<std::uint32_t> mentioned;
        variables_in(goal, 0, mentioned);
        for (const auto& entry : in_scope(search)) {
            if (!states_parts(entry.proposition)) {
                continue;
            }
            const auto& implication = std::get<k::Implies>(entry.proposition.node);
            std::set<std::uint32_t> stated;
            variables_in(*implication.conclusion, 0, stated);
            std::vector<k::Term> parts = parts_;
            parts_of(*implication.premise, parts);
            if (share_a_variable(mentioned, stated) && parts.size() <= kMaxConnectedParts) {
                parts_ = std::move(parts);
            }
        }
    }

    [[nodiscard]] bool applies() const {
        return !parts_.empty();
    }

    // The goal where the parts before `index` are decided.
    std::optional<k::ProofTerm> from(std::size_t index) const {
        if (index == parts_.size()) {
            Conclusions conclusions;
            const Scope available = in_scope(search_);
            for (std::size_t position = 0; position < available.size(); ++position) {
                if (states_parts(available[position].proposition)) {
                    conclusions.use(available, position, search_);
                }
            }
            return conclusions.prove(goal_, search_);
        }
        const k::Term& part = parts_[index];
        if (search_.arithmetic(k::predicate(part, true)) || search_.arithmetic(k::predicate(part, false))) {
            return from(index + 1);
        }
        auto when_true = search_.supposing(k::predicate(part, true), [&] { return from(index + 1); });
        if (!when_true) {
            return std::nullopt;
        }
        auto when_false = search_.supposing(k::predicate(part, false), [&] { return from(index + 1); });
        if (!when_false) {
            return std::nullopt;
        }
        return cases_on(part, goal_, std::move(*when_true), std::move(*when_false));
    }

  private:
    // Whether `proposition` is an implication whose premise connects parts.
    static bool states_parts(const k::Proposition& proposition) {
        const auto* implication = std::get_if<k::Implies>(&proposition.node);
        return implication != nullptr && (std::holds_alternative<k::And>(implication->premise->node) ||
                                          std::holds_alternative<k::Or>(implication->premise->node));
    }

    const k::Proposition& goal_;
    const BooleanSearch& search_;
    std::vector<k::Term> parts_;
};

} // namespace

std::optional<k::ProofTerm> table_case_split(const k::Proposition& goal, const BooleanSearch& search,
                                             BooleanBudget& budget) {
    if (budget.tabling || budget.tables >= kMaxTableAnalyses) {
        return std::nullopt;
    }
    const Scope concluding = concluded(in_scope(search));
    std::optional<Table> table = table_in(concluding, false);
    // A comparison's own two outcomes are cases the cuts of a range refine.
    if (!table || table->type.width == 1) {
        if (std::optional<Table> ranges = table_in(concluding, true)) {
            table = std::move(ranges);
        }
    }
    if (!table) {
        return std::nullopt;
    }
    // Only a goal that mentions what the table states could use a case of it,
    // and one that bounds what the cases are taken on may need the last case
    // refuted, as `steps + 1 <= 9` needs where only `steps == 9`'s conclusion
    // contradicts the path. A goal equating a term with a literal, as the
    // premise `step == 10` an implication's use is attempted with, is the
    // shape of a case's premise rather than of a bound, and begins none.
    std::set<std::uint32_t> mentioned;
    variables_in(goal, 0, mentioned);
    const std::optional<Guard> equation = literal_equality(goal);
    if (!share_a_variable(mentioned, table->stated) &&
        (!share_a_variable(mentioned, table->read) || (equation && equation->type.width > 1))) {
        return std::nullopt;
    }
    ++budget.tables;
    budget.tabling = true;
    auto proof = under_concluded(search, goal, *table, [&] {
        std::vector<std::size_t> conjunctions;
        const std::vector<k::Proposition> premises = search.premises();
        for (std::size_t position = 0; position < premises.size(); ++position) {
            if (std::holds_alternative<k::And>(premises[position].node)) {
                conjunctions.push_back(position);
            }
        }
        std::ranges::reverse(conjunctions);
        return under_sides(search, goal, std::move(conjunctions), [&] { return Chain(*table, goal, search).from(0); });
    });
    budget.tabling = false;
    return proof;
}

std::optional<k::ProofTerm> connected_case_split(const k::Proposition& goal, const BooleanSearch& search,
                                                 BooleanBudget& budget) {
    if (budget.connecting || budget.connected >= kMaxConnectedAnalyses) {
        return std::nullopt;
    }
    const Connected connected(goal, search);
    if (!connected.applies()) {
        return std::nullopt;
    }
    ++budget.connected;
    budget.connecting = true;
    auto proof = connected.from(0);
    budget.connecting = false;
    return proof;
}

} // namespace cppl::automation
