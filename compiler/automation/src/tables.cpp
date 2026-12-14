#include "tables.hpp"

#include "boolean_cases.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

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

using Available = std::vector<std::pair<k::Proposition, k::ProofTerm>>;

// The premises in scope, the newest first, so a side `under_sides` supposed is
// reached by its own hypothesis before the conjunction it was taken from.
Available in_scope(const BooleanSearch& search) {
    const std::vector<k::Proposition> premises = search.premises();
    Available available;
    for (std::size_t index = premises.size(); index > 0; --index) {
        offer_sides(premises[index - 1],
                    k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises.size() - index)}),
                    available);
    }
    return available;
}

// `available` with the sides of the conclusion of each implication among its
// entries whose premise is one of them as stated, as arithmetic concludes them
// in its own scope.
Available concluded(Available available) {
    const std::size_t stated = available.size();
    for (std::size_t index = 0; index < stated; ++index) {
        const auto* implication = std::get_if<k::Implies>(&available[index].first.node);
        if (implication == nullptr) {
            continue;
        }
        const auto premise =
            std::ranges::find_if(available, [&](const auto& entry) { return entry.first == *implication->premise; });
        if (premise == available.end()) {
            continue;
        }
        k::Proposition conclusion = *implication->conclusion;
        k::ProofTerm evidence =
            k::ProofTerm::implication_elimination(available[index].first, available[index].second, premise->second);
        offer_sides(conclusion, std::move(evidence), available);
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

// The term and the literal value an implication's premise equates, `x == c` or
// `c == x` at an integer type.
struct Equated {
    k::IntType type;
    k::Term subject;
    k::Wide value = 0;
};

std::optional<Equated> literal_equality(const k::Proposition& proposition) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return std::nullopt;
    }
    const auto* right = std::get_if<k::Literal>(&equality->rhs.node);
    const auto* left = std::get_if<k::Literal>(&equality->lhs.node);
    if ((right == nullptr) == (left == nullptr)) {
        return std::nullopt;
    }
    return Equated{equality->type.integer_type(), right != nullptr ? equality->lhs : equality->rhs,
                   right != nullptr ? right->value : left->value};
}

std::optional<Equated> equated(const k::Proposition& proposition) {
    const auto* implication = std::get_if<k::Implies>(&proposition.node);
    return implication != nullptr ? literal_equality(*implication->premise) : std::nullopt;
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

// A subject at least two implications in scope are premised on the values of,
// those values, smallest first, the variables their conclusions mention and
// the variables the subject mentions.
struct Table {
    k::IntType type;
    k::Term subject;
    std::vector<k::Wide> values;
    std::set<std::uint32_t> stated;
    std::set<std::uint32_t> read;
};

std::optional<Table> table_in(const Available& available) {
    std::vector<Table> tables;
    for (const auto& entry : available) {
        const std::optional<Equated> found = equated(entry.first);
        if (!found) {
            continue;
        }
        auto table = std::ranges::find_if(
            tables, [&](const Table& known) { return known.type == found->type && known.subject == found->subject; });
        if (table == tables.end()) {
            tables.push_back(Table{found->type, found->subject, {}, {}, {}});
            table = std::prev(tables.end());
        }
        if (!std::ranges::contains(table->values, found->value)) {
            table->values.push_back(found->value);
        }
    }
    for (Table& table : tables) {
        if (table.values.size() < 2 || table.values.size() > kMaxTableValues) {
            continue;
        }
        std::ranges::sort(table.values);
        for (const auto& entry : available) {
            const std::optional<Equated> found = equated(entry.first);
            if (found && found->type == table.type && found->subject == table.subject) {
                variables_in(*std::get<k::Implies>(entry.first.node).conclusion, 0, table.stated);
            }
        }
        variables_of(table.subject, table.read);
        return std::move(table);
    }
    return std::nullopt;
}

// Whether `proposition` or a side of it states a case of `table`.
bool states_a_case(const k::Proposition& proposition, const Table& table) {
    if (const std::optional<Equated> found = equated(proposition);
        found && found->type == table.type && found->subject == table.subject) {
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
    const Available available = in_scope(search);
    for (const auto& [proposition, proof] : available) {
        const auto* implication = std::get_if<k::Implies>(&proposition.node);
        if (implication == nullptr || !states_a_case(*implication->conclusion, table) ||
            std::ranges::any_of(available,
                                [&](const auto& entry) { return entry.first == *implication->conclusion; })) {
            continue;
        }
        const auto premise =
            std::ranges::find_if(available, [&](const auto& entry) { return entry.first == *implication->premise; });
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
            k::ProofTerm::implication_elimination(proposition, proof, premise->second));
    }
    return body();
}

k::ProofTerm cases_on(const k::Term& condition, const k::Proposition& goal, k::ProofTerm when_true,
                      k::ProofTerm when_false) {
    return k::ProofTerm::conditional_elimination(k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1),
                                                 k::Term::literal(k::kBoolean, 0), k::shift(goal, 1),
                                                 std::move(when_true), std::move(when_false));
}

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
            return excluded_or_proven();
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
    std::optional<k::ProofTerm> excluded_or_proven() const {
        if (auto refuted = search_.arithmetic(k::Proposition::falsity())) {
            return k::ProofTerm::falsity_elimination(std::move(*refuted));
        }
        return search_.prove(goal_);
    }

    // The goal where the subject is at most `value` and at least every value
    // before it: the implications premised on `subject == value` are used
    // where arithmetic proves their premise, each conclusion supposed.
    std::optional<k::ProofTerm> at(k::Wide value) const {
        if (auto refuted = search_.arithmetic(k::Proposition::falsity())) {
            return k::ProofTerm::falsity_elimination(std::move(*refuted));
        }
        std::vector<k::Proposition> conclusions;
        std::vector<k::ProofTerm> evidence;
        const Available available = in_scope(search_);
        for (const auto& [proposition, proof] : available) {
            const std::optional<Equated> found = equated(proposition);
            if (!found || !(found->type == table_.type) || !(found->subject == table_.subject) ||
                found->value != value) {
                continue;
            }
            const auto& implication = std::get<k::Implies>(proposition.node);
            if (std::ranges::contains(conclusions, *implication.conclusion) ||
                std::ranges::any_of(available,
                                    [&](const auto& entry) { return entry.first == *implication.conclusion; })) {
                continue;
            }
            std::optional<k::ProofTerm> premise = search_.arithmetic(*implication.premise);
            if (!premise) {
                continue;
            }
            conclusions.push_back(*implication.conclusion);
            evidence.push_back(k::ProofTerm::implication_elimination(proposition, proof, std::move(*premise)));
        }
        std::optional<k::ProofTerm> body = under(conclusions);
        if (!body) {
            return std::nullopt;
        }
        // `body` proves `c1 -> (c2 -> ... goal)`; each conclusion's evidence
        // discharges the outermost premise in turn.
        k::ProofTerm proof = std::move(*body);
        for (std::size_t index = 0; index < conclusions.size(); ++index) {
            proof = k::ProofTerm::implication_elimination(implied(std::span{conclusions}.subspan(index)),
                                                          std::move(proof), std::move(evidence[index]));
        }
        return proof;
    }

    // `c1 -> (c2 -> ... goal)` for the conclusions `cs`.
    k::Proposition implied(std::span<const k::Proposition> conclusions) const {
        k::Proposition result = goal_;
        for (const k::Proposition& conclusion : std::views::reverse(conclusions)) {
            result = k::Proposition::implication(conclusion, std::move(result));
        }
        return result;
    }

    std::optional<k::ProofTerm> under(std::span<const k::Proposition> conclusions) const {
        if (conclusions.empty()) {
            return search_.prove(goal_);
        }
        return search_.supposing(conclusions.front(), [&] { return under(conclusions.subspan(1)); });
    }

    const Table& table_;
    const k::Proposition& goal_;
    const BooleanSearch& search_;
};

} // namespace

std::optional<k::ProofTerm> table_case_split(const k::Proposition& goal, const BooleanSearch& search,
                                             BooleanBudget& budget) {
    if (budget.tabling || budget.tables >= kMaxTableAnalyses) {
        return std::nullopt;
    }
    const std::optional<Table> table = table_in(concluded(in_scope(search)));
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
    const std::optional<Equated> equation = literal_equality(goal);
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

} // namespace cppl::automation
