#include "float_rows.hpp"

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "lemma_rows.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// The row numbers asked of the table. A number the table has no row for, at
// the types asked, is skipped, so a row added to the table is read with the
// rest; this is a cost threshold of the search, not a statement of the table.
constexpr std::uint32_t kMaxRow = 96;
// The rows one search instantiates, and the rows one row's premises may be
// proven by in turn.
constexpr std::size_t kMaxUses = 48;
constexpr std::size_t kMaxOpen = 3;

// A row with its quantifiers and premises taken apart: under `binders`
// quantifiers, `premises` imply `conclusion`.
struct Row {
    std::uint32_t number = 0;
    std::vector<k::Type> types;
    k::Proposition whole;
    std::size_t binders = 0;
    std::vector<k::Proposition> premises;
    k::Proposition conclusion;
};

// The term each quantifier of a row is instantiated at, by the index its
// variable has under all of them; none yet where nothing fixed it.
using Binding = std::vector<std::optional<k::Term>>;

// A premise in scope, or a side of one, with the evidence that reaches it.
using Available = std::vector<std::pair<k::Proposition, k::ProofTerm>>;

Row take_apart(std::uint32_t number, std::vector<k::Type> types, k::Proposition whole) {
    Row row{number, std::move(types), std::move(whole), 0, {}, k::Proposition::falsity()};
    const k::Proposition* at = &row.whole;
    while (const auto* quantified = std::get_if<k::Forall>(&at->node)) {
        ++row.binders;
        at = &*quantified->body;
    }
    while (const auto* implication = std::get_if<k::Implies>(&at->node)) {
        row.premises.push_back(*implication->premise);
        at = &*implication->conclusion;
    }
    row.conclusion = *at;
    return row;
}

bool match(const k::Term& pattern, const k::Term& target, Binding& binding);

bool match_all(const std::vector<k::Term>& patterns, const std::vector<k::Term>& targets, Binding& binding) {
    if (patterns.size() != targets.size()) {
        return false;
    }
    for (std::size_t index = 0; index < patterns.size(); ++index) {
        if (!match(patterns[index], targets[index], binding)) {
            return false;
        }
    }
    return true;
}

// Whether `pattern`, a term of a row under all its quantifiers, states
// `target` with each quantifier's variable at one term throughout. A row is
// closed, so every variable it mentions is one of its quantifiers'.
bool match(const k::Term& pattern, const k::Term& target, Binding& binding) {
    if (const auto* variable = std::get_if<k::Var>(&pattern.node)) {
        if (variable->index.value >= binding.size()) {
            return false;
        }
        std::optional<k::Term>& bound = binding[variable->index.value];
        if (!bound.has_value()) {
            bound = target;
            return true;
        }
        return *bound == target;
    }
    if (const auto* operation = std::get_if<k::Prim>(&pattern.node)) {
        const auto* stated = std::get_if<k::Prim>(&target.node);
        return stated != nullptr && stated->op == operation->op && stated->type == operation->type &&
               match_all(operation->arguments, stated->arguments, binding);
    }
    if (const auto* operation = std::get_if<k::FloatPrim>(&pattern.node)) {
        const auto* stated = std::get_if<k::FloatPrim>(&target.node);
        return stated != nullptr && stated->op == operation->op && stated->type == operation->type &&
               match_all(operation->arguments, stated->arguments, binding);
    }
    if (std::holds_alternative<k::Literal>(pattern.node) || std::holds_alternative<k::FloatLiteral>(pattern.node)) {
        return pattern == target;
    }
    return false;
}

bool match(const k::Proposition& pattern, const k::Proposition& target, Binding& binding) {
    if (const auto* equality = std::get_if<k::Eq>(&pattern.node)) {
        const auto* stated = std::get_if<k::Eq>(&target.node);
        return stated != nullptr && stated->type == equality->type && match(equality->lhs, stated->lhs, binding) &&
               match(equality->rhs, stated->rhs, binding);
    }
    if (const auto* sides = std::get_if<k::Or>(&pattern.node)) {
        const auto* stated = std::get_if<k::Or>(&target.node);
        return stated != nullptr && match(*sides->left, *stated->left, binding) &&
               match(*sides->right, *stated->right, binding);
    }
    if (const auto* sides = std::get_if<k::And>(&pattern.node)) {
        const auto* stated = std::get_if<k::And>(&target.node);
        return stated != nullptr && match(*sides->left, *stated->left, binding) &&
               match(*sides->right, *stated->right, binding);
    }
    return std::holds_alternative<k::Falsity>(pattern.node) && std::holds_alternative<k::Falsity>(target.node);
}

// Whether `term` mentions a variable at all, or one of a row's quantifiers
// that `binding` does not fix yet.
bool mentions_variable(const k::Term& term, const Binding* unbound_in) {
    if (const auto* variable = std::get_if<k::Var>(&term.node)) {
        return unbound_in == nullptr ||
               (variable->index.value < unbound_in->size() && !(*unbound_in)[variable->index.value].has_value());
    }
    const std::vector<k::Term>* arguments = nullptr;
    if (const auto* operation = std::get_if<k::Prim>(&term.node)) {
        arguments = &operation->arguments;
    } else if (const auto* floating = std::get_if<k::FloatPrim>(&term.node)) {
        arguments = &floating->arguments;
    } else if (const auto* call = std::get_if<k::Call>(&term.node)) {
        arguments = &call->arguments;
    } else if (const auto* projection = std::get_if<k::Projection>(&term.node)) {
        arguments = &projection->arguments;
    } else if (const auto* element = std::get_if<k::Element>(&term.node)) {
        arguments = &element->arguments;
    }
    return arguments != nullptr && std::ranges::any_of(*arguments, [&](const k::Term& argument) {
               return mentions_variable(argument, unbound_in);
           });
}

bool mentions_variable(const k::Proposition& proposition, const Binding* unbound_in) {
    if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        return mentions_variable(equality->lhs, unbound_in) || mentions_variable(equality->rhs, unbound_in);
    }
    if (const auto* sides = std::get_if<k::Or>(&proposition.node)) {
        return mentions_variable(*sides->left, unbound_in) || mentions_variable(*sides->right, unbound_in);
    }
    if (const auto* sides = std::get_if<k::And>(&proposition.node)) {
        return mentions_variable(*sides->left, unbound_in) || mentions_variable(*sides->right, unbound_in);
    }
    if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        return mentions_variable(*implication->premise, unbound_in) ||
               mentions_variable(*implication->conclusion, unbound_in);
    }
    // A binder inside is read conservatively, as mentioning one.
    return !std::holds_alternative<k::Falsity>(proposition.node);
}

// The float formats and the integer types `term` is stated at, the types a
// row is asked at. A variable's type is its binder's.
void types_in(const k::Term& term, std::span<const k::Type> binders, std::vector<k::Type>& floats,
              std::vector<k::Type>& integers) {
    const auto add = [](std::vector<k::Type>& found, const k::Type& type) {
        if (!std::ranges::contains(found, type)) {
            found.push_back(type);
        }
    };
    if (const auto* variable = std::get_if<k::Var>(&term.node)) {
        if (variable->index.value < binders.size()) {
            const k::Type& type = binders[binders.size() - 1 - variable->index.value];
            if (type.is_float()) {
                add(floats, type);
            } else if (type.is_integer()) {
                add(integers, type);
            }
        }
    } else if (const auto* literal = std::get_if<k::Literal>(&term.node)) {
        add(integers, k::Type{literal->type});
    } else if (const auto* constant = std::get_if<k::FloatLiteral>(&term.node)) {
        add(floats, k::Type::floating(constant->format));
    } else if (const auto* operation = std::get_if<k::Prim>(&term.node)) {
        add(integers, k::Type{operation->type});
        for (const k::Term& argument : operation->arguments) {
            types_in(argument, binders, floats, integers);
        }
    } else if (const auto* floating = std::get_if<k::FloatPrim>(&term.node)) {
        add(floating->type.is_float() ? floats : integers, floating->type);
        for (const k::Term& argument : floating->arguments) {
            types_in(argument, binders, floats, integers);
        }
    }
}

void types_in(const k::Proposition& proposition, std::span<const k::Type> binders, std::vector<k::Type>& floats,
              std::vector<k::Type>& integers) {
    if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        types_in(equality->lhs, binders, floats, integers);
        types_in(equality->rhs, binders, floats, integers);
    } else if (const auto* sides = std::get_if<k::Or>(&proposition.node)) {
        types_in(*sides->left, binders, floats, integers);
        types_in(*sides->right, binders, floats, integers);
    }
}

// Each premise in scope and, by conjunction elimination, each side of one,
// with the evidence that reaches it.
void offer(const k::Proposition& proposition, k::ProofTerm evidence, Available& available) {
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        offer(*conjunction->left, k::ProofTerm::conjunction_elimination(proposition, evidence, false), available);
        offer(*conjunction->right, k::ProofTerm::conjunction_elimination(proposition, evidence, true), available);
    }
    available.emplace_back(proposition, std::move(evidence));
}

class RowSearch {
  public:
    RowSearch(const FloatSearch& search, FloatBudget& budget) : search_(search), budget_(budget) {}

    std::optional<k::ProofTerm> prove(const k::Proposition& goal) {
        std::vector<k::Type> floats;
        std::vector<k::Type> integers;
        types_in(goal, search_.binders, floats, integers);
        if (floats.empty()) {
            return std::nullopt;
        }
        const std::vector<k::Proposition> premises = search_.premises();
        for (std::size_t index = 0; index < premises.size(); ++index) {
            offer(premises[index],
                  k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises.size() - 1 - index)}),
                  available_);
        }
        for (std::uint32_t number = 0; number < kMaxRow; ++number) {
            // FloatOrders searches these paths once. Backward search through
            // symmetry would alternate the same two goals until the budget runs out.
            if (number >= rows::feq_refl && number <= rows::fle_not_nan_r) {
                continue;
            }
            for (const k::Type& format : floats) {
                std::vector<std::vector<k::Type>> asked{{format}};
                for (const k::Type& integer : integers) {
                    asked.push_back({format, integer});
                }
                for (std::vector<k::Type>& types : asked) {
                    std::optional<k::Proposition> whole = k::float_row(number, types);
                    if (!whole.has_value()) {
                        continue;
                    }
                    const Row row = take_apart(number, std::move(types), std::move(*whole));
                    Binding binding(row.binders);
                    if (!match(row.conclusion, goal, binding)) {
                        continue;
                    }
                    if (++budget_.uses > kMaxUses) {
                        return std::nullopt;
                    }
                    if (auto proof = complete(row, std::move(binding), 0)) {
                        return proof;
                    }
                }
            }
        }
        return std::nullopt;
    }

  private:
    // Fixes each quantifier the conclusion left open from a premise in scope
    // its row premise states, then instantiates the row.
    std::optional<k::ProofTerm> complete(const Row& row, Binding binding, std::size_t next) {
        while (next < row.premises.size() && !mentions_variable(row.premises[next], &binding)) {
            ++next;
        }
        if (next == row.premises.size()) {
            if (std::ranges::any_of(binding, [](const std::optional<k::Term>& term) { return !term.has_value(); })) {
                return std::nullopt;
            }
            return instantiate(row, binding);
        }
        for (const auto& entry : available_) {
            Binding tried = binding;
            if (match(row.premises[next], entry.first, tried)) {
                if (auto proof = complete(row, std::move(tried), next + 1)) {
                    return proof;
                }
            }
        }
        return std::nullopt;
    }

    // The row at `binding`, by eliminating its quantifiers, outermost first,
    // and then its premises, each established in scope.
    std::optional<k::ProofTerm> instantiate(const Row& row, const Binding& binding) {
        k::Proposition current = row.whole;
        k::ProofTerm proof = k::ProofTerm::float_fact(row.number, row.types);
        for (std::size_t level = 0; level < row.binders; ++level) {
            const std::optional<k::Term>& bound = binding[row.binders - 1 - level];
            if (!bound.has_value()) {
                return std::nullopt;
            }
            const k::Term& argument = *bound;
            k::Proposition body = k::instantiate(*std::get<k::Forall>(current.node).body, argument);
            proof = k::ProofTerm::forall_elimination(current, std::move(proof), argument);
            current = std::move(body);
        }
        ++budget_.open;
        while (const auto* implication = std::get_if<k::Implies>(&current.node)) {
            std::optional<k::ProofTerm> premise = establish(*implication->premise);
            if (!premise.has_value()) {
                --budget_.open;
                return std::nullopt;
            }
            k::Proposition conclusion = *implication->conclusion;
            proof = k::ProofTerm::implication_elimination(current, std::move(proof), std::move(*premise));
            current = std::move(conclusion);
        }
        --budget_.open;
        return proof;
    }

    // A row's premise: a premise in scope that states it, the kernel's own
    // evaluation where it is closed, or else the search's evidence for it.
    std::optional<k::ProofTerm> establish(const k::Proposition& premise) {
        const auto stated = std::ranges::find_if(available_, [&](const auto& entry) { return entry.first == premise; });
        if (stated != available_.end()) {
            return stated->second;
        }
        if (!mentions_variable(premise, nullptr) &&
            k::check(*search_.context, premise, k::ProofTerm::reflexivity(), k::CoreLimits{}).has_value()) {
            return k::ProofTerm::reflexivity();
        }
        return search_.prove(premise);
    }

    const FloatSearch& search_;
    FloatBudget& budget_;
    Available available_;
};

} // namespace

std::optional<k::ProofTerm> float_row_evidence(const k::Proposition& goal, const FloatSearch& search,
                                               FloatBudget& budget) {
    if (budget.open >= kMaxOpen || budget.uses >= kMaxUses) {
        return std::nullopt;
    }
    return RowSearch(search, budget).prove(goal);
}

} // namespace cppl::automation
