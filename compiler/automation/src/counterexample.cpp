#include "counterexample.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <ranges>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

// Three-valued truth: what the evaluation of a closed proposition established.
// Unknown is never read as either of the others.
enum class Truth : std::uint8_t { False, True, Unknown };

// The leading quantifiers of a goal and the body beneath them, or nothing when
// one of them is not over a machine integer.
struct Prefix {
    std::vector<kernel::IntType> binders;
    const kernel::Proposition* body = nullptr;
};

std::optional<Prefix> leading_binders(const kernel::Proposition& goal, std::size_t max_binders) {
    Prefix prefix;
    const kernel::Proposition* current = &goal;
    while (const auto* quantified = std::get_if<kernel::Forall>(&current->node)) {
        if (!quantified->binder.is_integer() || prefix.binders.size() == max_binders) {
            return std::nullopt;
        }
        const kernel::IntType& type = quantified->binder.integer_type();
        if (!kernel::is_supported(type)) {
            return std::nullopt;
        }
        prefix.binders.push_back(type);
        current = &*quantified->body;
    }
    prefix.body = current;
    return prefix;
}

// Every literal of the goal, wherever it stands, in the order met. Terms are
// walked with an explicit stack, so a deep term costs memory, not stack.
void collect_literals(const kernel::Term& root, std::vector<kernel::Literal>& literals) {
    std::vector<const kernel::Term*> pending{&root};
    while (!pending.empty()) {
        const kernel::Term* term = pending.back();
        pending.pop_back();
        std::visit(
            [&](const auto& node) {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, kernel::Literal>) {
                    literals.push_back(node);
                } else if constexpr (!std::is_same_v<Node, kernel::Var> &&
                                     !std::is_same_v<Node, kernel::FloatLiteral>) {
                    for (const kernel::Term& argument : std::views::reverse(node.arguments)) {
                        pending.push_back(&argument);
                    }
                }
            },
            term->node);
    }
}

void collect_literals(const kernel::Proposition& root, std::vector<kernel::Literal>& literals) {
    std::vector<const kernel::Proposition*> pending{&root};
    while (!pending.empty()) {
        const kernel::Proposition* proposition = pending.back();
        pending.pop_back();
        if (const auto* equality = std::get_if<kernel::Eq>(&proposition->node)) {
            collect_literals(equality->lhs, literals);
            collect_literals(equality->rhs, literals);
        } else if (const auto* quantified = std::get_if<kernel::Forall>(&proposition->node)) {
            pending.push_back(&*quantified->body);
        } else if (const auto* implication = std::get_if<kernel::Implies>(&proposition->node)) {
            pending.push_back(&*implication->conclusion);
            pending.push_back(&*implication->premise);
        } else if (const auto* conjunction = std::get_if<kernel::And>(&proposition->node)) {
            pending.push_back(&*conjunction->right);
            pending.push_back(&*conjunction->left);
        } else if (const auto* disjunction = std::get_if<kernel::Or>(&proposition->node)) {
            pending.push_back(&*disjunction->right);
            pending.push_back(&*disjunction->left);
        }
    }
}

void offer(std::vector<kernel::Wide>& candidates, const kernel::IntType& type, kernel::Wide value,
           std::size_t max_candidates) {
    if (candidates.size() < max_candidates && kernel::is_representable(type, value) &&
        std::ranges::find(candidates, value) == candidates.end()) {
        candidates.push_back(value);
    }
}

// The values one quantifier is tried at, the likeliest to refute a claim about
// machine integers first: small values and the edges of the type, then every
// literal of the type the goal mentions and its neighbours.
std::vector<kernel::Wide> candidates_for(const kernel::IntType& type, const std::vector<kernel::Literal>& literals,
                                         std::size_t max_candidates) {
    std::vector<kernel::Wide> candidates;
    const kernel::Wide least = kernel::minimum_value(type);
    const kernel::Wide greatest = kernel::maximum_value(type);
    for (const kernel::Wide value : {kernel::Wide{0}, kernel::Wide{1}, kernel::Wide{2}, kernel::Wide{-1},
                                     kernel::Wide{-2}, least, least + 1, greatest, greatest - 1}) {
        offer(candidates, type, value, max_candidates);
    }
    for (const kernel::Literal& literal : literals) {
        // A literal outside its type is malformed, and has no neighbours.
        if (literal.type == type && kernel::is_representable(type, literal.value)) {
            offer(candidates, type, literal.value, max_candidates);
            offer(candidates, type, literal.value - 1, max_candidates);
            offer(candidates, type, literal.value + 1, max_candidates);
        }
    }
    return candidates;
}

// How many combinations the candidates make, saturating rather than wrapping.
std::size_t combinations(const std::vector<std::vector<kernel::Wide>>& candidates) {
    std::size_t total = 1;
    for (const auto& values : candidates) {
        if (!values.empty() && total > std::numeric_limits<std::size_t>::max() / values.size()) {
            return std::numeric_limits<std::size_t>::max();
        }
        total *= values.size();
    }
    return total;
}

// Drops the last candidate of the quantifier with the most until every
// combination can be evaluated, so each keeps its likeliest values rather than
// the innermost being explored exhaustively and the outermost hardly at all.
void trim(std::vector<std::vector<kernel::Wide>>& candidates, std::size_t max_assignments) {
    while (combinations(candidates) > max_assignments) {
        auto widest = std::ranges::max_element(
            candidates, [](const auto& left, const auto& right) { return left.size() < right.size(); });
        if (widest == candidates.end() || widest->size() <= 1) {
            return;
        }
        widest->pop_back();
    }
}

// Whether each equality the evaluation may reach is well typed beneath the
// leading quantifiers. A goal that is not is never evaluated: what the
// normalizer makes of an ill-typed term says nothing about the goal.
bool well_typed(const kernel::Context& context, const std::vector<kernel::Type>& locals,
                const kernel::Proposition& root, const kernel::CoreLimits& limits) {
    std::vector<const kernel::Proposition*> pending{&root};
    while (!pending.empty()) {
        const kernel::Proposition* proposition = pending.back();
        pending.pop_back();
        if (const auto* equality = std::get_if<kernel::Eq>(&proposition->node)) {
            const auto left = kernel::type_of(context, locals, equality->lhs, limits);
            const auto right = kernel::type_of(context, locals, equality->rhs, limits);
            if (!left || !right || !(*left == equality->type) || !(*right == equality->type)) {
                return false;
            }
        } else if (const auto* implication = std::get_if<kernel::Implies>(&proposition->node)) {
            pending.push_back(&*implication->premise);
            pending.push_back(&*implication->conclusion);
        } else if (const auto* conjunction = std::get_if<kernel::And>(&proposition->node)) {
            pending.push_back(&*conjunction->left);
            pending.push_back(&*conjunction->right);
        } else if (const auto* disjunction = std::get_if<kernel::Or>(&proposition->node)) {
            pending.push_back(&*disjunction->left);
            pending.push_back(&*disjunction->right);
        }
        // A nested quantifier is never evaluated, so what is under it is not
        // checked here either.
    }
    return true;
}

class Search {
  public:
    Search(const kernel::Context& context, const CounterexampleLimits& limits) : context_(context), limits_(limits) {
        core_.max_normalization_steps = limits.steps_per_normalization;
    }

    // Whether the closed proposition is false, true or neither as far as this
    // evaluation can tell.
    Truth evaluate(const kernel::Proposition& proposition, std::size_t depth) {
        if (depth > limits_.max_depth) {
            return Truth::Unknown;
        }
        if (const auto* equality = std::get_if<kernel::Eq>(&proposition.node)) {
            const std::optional<kernel::Literal> left = value_of(equality->lhs);
            if (!left.has_value()) {
                return Truth::Unknown;
            }
            const std::optional<kernel::Literal> right = value_of(equality->rhs);
            if (!right.has_value() || !(kernel::Type{left->type} == equality->type) ||
                !(kernel::Type{right->type} == equality->type)) {
                return Truth::Unknown;
            }
            return left->value == right->value ? Truth::True : Truth::False;
        }
        if (const auto* implication = std::get_if<kernel::Implies>(&proposition.node)) {
            const Truth premise = evaluate(*implication->premise, depth + 1);
            if (premise == Truth::False) {
                return Truth::True;
            }
            const Truth conclusion = evaluate(*implication->conclusion, depth + 1);
            if (conclusion == Truth::True) {
                return Truth::True;
            }
            return premise == Truth::True && conclusion == Truth::False ? Truth::False : Truth::Unknown;
        }
        if (const auto* conjunction = std::get_if<kernel::And>(&proposition.node)) {
            const Truth left = evaluate(*conjunction->left, depth + 1);
            if (left == Truth::False) {
                return Truth::False;
            }
            const Truth right = evaluate(*conjunction->right, depth + 1);
            if (right == Truth::False) {
                return Truth::False;
            }
            return left == Truth::True && right == Truth::True ? Truth::True : Truth::Unknown;
        }
        if (const auto* disjunction = std::get_if<kernel::Or>(&proposition.node)) {
            const Truth left = evaluate(*disjunction->left, depth + 1);
            if (left == Truth::True) {
                return Truth::True;
            }
            const Truth right = evaluate(*disjunction->right, depth + 1);
            if (right == Truth::True) {
                return Truth::True;
            }
            return left == Truth::False && right == Truth::False ? Truth::False : Truth::Unknown;
        }
        if (std::holds_alternative<kernel::Falsity>(proposition.node)) {
            return Truth::False;
        }
        // A nested quantifier: its instances are not enumerated.
        return Truth::Unknown;
    }

    // Instantiates the quantifier `binder` levels in at each of its candidates
    // in turn, outermost first, and evaluates each closed instance.
    bool refute(const kernel::Proposition& proposition, const std::vector<std::vector<kernel::Wide>>& candidates,
                const std::vector<kernel::IntType>& binders, std::size_t binder, std::vector<kernel::Wide>& chosen) {
        if (binder == binders.size()) {
            ++assignments_;
            return evaluate(proposition, 0) == Truth::False;
        }
        const auto& quantified = std::get<kernel::Forall>(proposition.node);
        for (const kernel::Wide value : candidates[binder]) {
            if (exhausted()) {
                return false;
            }
            chosen[binder] = value;
            const kernel::Proposition instance =
                kernel::instantiate(*quantified.body, kernel::Term::literal(binders[binder], value));
            if (refute(instance, candidates, binders, binder + 1, chosen)) {
                return true;
            }
        }
        return false;
    }

  private:
    [[nodiscard]] bool exhausted() const {
        return assignments_ >= limits_.max_assignments || normalizations_ >= limits_.max_normalizations;
    }

    std::optional<kernel::Literal> value_of(const kernel::Term& term) {
        if (normalizations_ >= limits_.max_normalizations) {
            return std::nullopt;
        }
        ++normalizations_;
        const std::expected<kernel::Term, kernel::CoreError> normal = kernel::normalize(context_, term, core_);
        if (!normal) {
            return std::nullopt;
        }
        const auto* literal = std::get_if<kernel::Literal>(&normal->node);
        if (literal == nullptr) {
            return std::nullopt;
        }
        return *literal;
    }

    const kernel::Context& context_;
    const CounterexampleLimits& limits_;
    kernel::CoreLimits core_;
    std::size_t assignments_ = 0;
    std::size_t normalizations_ = 0;
};

} // namespace

std::optional<Counterexample> find_counterexample(const kernel::Context& context, const kernel::Proposition& goal,
                                                  const std::vector<std::string>& names,
                                                  const CounterexampleLimits& limits) {
    const std::optional<Prefix> prefix = leading_binders(goal, limits.max_binders);
    if (!prefix.has_value()) {
        return std::nullopt;
    }

    kernel::CoreLimits core;
    core.max_normalization_steps = limits.steps_per_normalization;
    std::vector<kernel::Type> locals;
    locals.reserve(prefix->binders.size());
    for (const kernel::IntType& binder : prefix->binders) {
        locals.push_back(kernel::Type{binder});
    }
    if (!well_typed(context, locals, *prefix->body, core)) {
        return std::nullopt;
    }

    std::vector<kernel::Literal> literals;
    collect_literals(goal, literals);
    std::vector<std::vector<kernel::Wide>> candidates;
    candidates.reserve(prefix->binders.size());
    for (const kernel::IntType& binder : prefix->binders) {
        candidates.push_back(candidates_for(binder, literals, limits.max_candidates));
    }
    trim(candidates, limits.max_assignments);

    Search search(context, limits);
    std::vector<kernel::Wide> chosen(prefix->binders.size(), 0);
    if (!search.refute(goal, candidates, prefix->binders, 0, chosen)) {
        return std::nullopt;
    }

    Counterexample counterexample;
    for (std::size_t index = 0; index < chosen.size(); ++index) {
        std::string name = index < names.size() ? names[index] : std::string{};
        if (name.empty()) {
            name = "binder " + std::to_string(index + 1);
        }
        counterexample.assignments.push_back(Assignment{std::move(name), prefix->binders[index], chosen[index]});
    }
    return counterexample;
}

std::string describe(const Counterexample& counterexample) {
    std::string text = "the goal is false";
    for (std::size_t index = 0; index < counterexample.assignments.size(); ++index) {
        const Assignment& assignment = counterexample.assignments[index];
        text += index == 0 ? " when " : ", ";
        text += assignment.name + " = " + kernel::describe(assignment.value);
    }
    return text;
}

} // namespace cppl::automation
