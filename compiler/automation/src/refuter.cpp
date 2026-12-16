#include "refuter.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/refutation/refute.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// The propositions numbered and the answers kept; past either, all are
// forgotten.
constexpr std::size_t kMaxPropositions = std::size_t{1} << 14U;
constexpr std::size_t kMaxAnswers = std::size_t{1} << 15U;
// The valuations kept for one scope, the latest ones.
constexpr std::size_t kMaxValuations = 16;
// Every scope starts with 0 and 1 for each of this many integers, outermost
// first, and for those after them what the last of these has.
constexpr std::size_t kCornerBinders = 3;

void mix(std::uint64_t& hash, std::uint64_t value) {
    hash = (hash ^ value) * 0x9e3779b97f4a7c15U;
    hash ^= hash >> 32U;
}

// Equal terms and propositions hash equally; types, which rarely tell two
// propositions apart, are left to the comparison.
void mix(std::uint64_t& hash, const k::Term& term) {
    mix(hash, term.node.index());
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.op; }) {
                mix(hash, static_cast<std::uint64_t>(node.op));
            } else if constexpr (requires { node.callee; }) {
                mix(hash, node.callee.value);
            } else if constexpr (requires { node.index.value; }) {
                mix(hash, node.index.value);
            } else if constexpr (requires { node.index; }) {
                mix(hash, node.index);
            } else if constexpr (requires { node.value; }) {
                mix(hash, static_cast<std::uint64_t>(node.value));
            } else if constexpr (requires { node.bits; }) {
                mix(hash, node.bits);
            }
            if constexpr (requires { node.arguments; }) {
                for (const k::Term& argument : node.arguments) {
                    mix(hash, argument);
                }
            }
        },
        term.node);
}

void mix(std::uint64_t& hash, const k::Proposition& proposition) {
    mix(hash, proposition.node.index());
    std::visit(
        [&](const auto& node) {
            if constexpr (requires { node.lhs; }) {
                mix(hash, node.lhs);
                mix(hash, node.rhs);
            } else if constexpr (requires { node.body; }) {
                mix(hash, *node.body);
            } else if constexpr (requires { node.premise; }) {
                mix(hash, *node.premise);
                mix(hash, *node.conclusion);
            } else if constexpr (requires { node.left; }) {
                mix(hash, *node.left);
                mix(hash, *node.right);
            }
        },
        proposition.node);
}

// `term` with each binder that has a value, the outermost first, replaced by
// it.
k::Term at(const k::Term& term, const std::vector<std::optional<k::Term>>& values) {
    if (const auto* variable = std::get_if<k::Var>(&term.node)) {
        const std::size_t index = variable->index.value;
        if (index >= values.size()) {
            return term;
        }
        return values[values.size() - 1 - index].value_or(term);
    }
    k::Term replaced = term;
    std::visit(
        [&](auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (k::Term& argument : node.arguments) {
                    argument = at(argument, values);
                }
            }
        },
        replaced.node);
    return replaced;
}

// 0 or 1 for each integer of `binders`, by the bits of `corner`; -1 for 1 in a
// type of one signed bit.
std::vector<std::optional<k::Term>> corner_of(std::span<const k::Type> binders, std::size_t corner) {
    std::vector<std::optional<k::Term>> values;
    values.reserve(binders.size());
    std::size_t integers = 0;
    for (const k::Type& binder : binders) {
        if (!binder.is_integer()) {
            values.emplace_back();
            continue;
        }
        const std::size_t bit = std::min(integers, kCornerBinders - 1);
        const k::IntType& type = binder.integer_type();
        const k::Wide other = k::is_representable(type, 1) ? 1 : -1;
        values.emplace_back(k::Term::literal(type, (corner >> bit & 1U) != 0 ? other : 0));
        ++integers;
    }
    return values;
}

// Three-valued truth: nothing where it is not known.
std::optional<bool> negated(std::optional<bool> truth) {
    return truth ? std::optional(!*truth) : std::nullopt;
}

std::optional<bool> both(std::optional<bool> left, std::optional<bool> right) {
    if (left == false || right == false) {
        return false;
    }
    return left && right ? std::optional(true) : std::nullopt;
}

// What `solution` gives each integer of `binders`, outermost first, and 0 where
// `system` states nothing of it.
std::vector<std::optional<k::Term>> values_of(std::span<const k::Type> binders, const k::ArithmeticSystem& system,
                                              const std::vector<k::Wide>& solution) {
    std::vector<std::optional<k::Term>> values;
    values.reserve(binders.size());
    for (const k::Type& binder : binders) {
        values.push_back(binder.is_integer() ? std::optional(k::Term::literal(binder.integer_type(), 0))
                                             : std::nullopt);
    }
    for (std::size_t index = 0; index < solution.size(); ++index) {
        const k::ArithmeticVariable& variable = system.variables[index];
        const auto* stated = std::get_if<k::Var>(&variable.term.node);
        if (variable.role != k::VariableRole::Value || stated == nullptr || stated->index.value >= binders.size()) {
            continue;
        }
        const std::size_t position = binders.size() - 1 - stated->index.value;
        if (values[position] && k::is_representable(binders[position].integer_type(), solution[index])) {
            values[position] = k::Term::literal(binders[position].integer_type(), solution[index]);
        }
    }
    return values;
}

} // namespace

std::size_t Refuter::Hash::operator()(const k::Proposition& proposition) const {
    std::uint64_t hash = 0;
    mix(hash, proposition);
    return static_cast<std::size_t>(hash);
}

std::uint32_t Refuter::numbered(const k::Proposition& proposition) {
    return numbers_.try_emplace(proposition, static_cast<std::uint32_t>(numbers_.size())).first->second;
}

std::size_t Refuter::scope_of(std::span<const k::Type> binders) {
    const auto found =
        std::ranges::find_if(scopes_, [&](const Scope& scope) { return std::ranges::equal(scope.binders, binders); });
    const auto position = static_cast<std::size_t>(found - scopes_.begin());
    if (found == scopes_.end()) {
        Scope& scope = scopes_.emplace_back();
        scope.binders.assign(binders.begin(), binders.end());
        for (std::size_t corner = 0; corner < std::size_t{1} << kCornerBinders; ++corner) {
            std::vector<std::optional<k::Term>> values = corner_of(binders, corner);
            if (!std::ranges::contains(scope.valuations, values, &Valuation::values)) {
                scope.valuations.push_back(Valuation{std::move(values), {}});
            }
        }
    }
    return position;
}

std::optional<bool> Refuter::truth(Valuation& valuation, const k::Proposition& proposition) {
    const auto [entry, fresh] = valuation.truths.try_emplace(numbered(proposition), std::nullopt);
    std::optional<bool>& known = entry->second;
    if (!fresh) {
        return known;
    }
    if (std::holds_alternative<k::Falsity>(proposition.node)) {
        known = false;
    } else if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        known = both(truth(valuation, *conjunction->left), truth(valuation, *conjunction->right));
    } else if (const auto* disjunction = std::get_if<k::Or>(&proposition.node)) {
        known = negated(
            both(negated(truth(valuation, *disjunction->left)), negated(truth(valuation, *disjunction->right))));
    } else if (const auto* implication = std::get_if<k::Implies>(&proposition.node)) {
        known =
            negated(both(truth(valuation, *implication->premise), negated(truth(valuation, *implication->conclusion))));
    } else if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        const auto lhs = k::normalize(context_, at(equality->lhs, valuation.values), k::CoreLimits{});
        const auto rhs = k::normalize(context_, at(equality->rhs, valuation.values), k::CoreLimits{});
        const auto* left = lhs ? std::get_if<k::Literal>(&lhs->node) : nullptr;
        const auto* right = rhs ? std::get_if<k::Literal>(&rhs->node) : nullptr;
        if (left != nullptr && right != nullptr) {
            known = left->value == right->value;
        }
    }
    return known;
}

void Refuter::bound() {
    if (numbers_.size() >= kMaxPropositions || answered_.size() >= kMaxAnswers) {
        numbers_.clear();
        scopes_.clear();
        answered_.clear();
        stated_.reset();
    }
}

bool Refuter::fails(std::span<const k::Type> binders, std::span<const k::Proposition> premises,
                    const k::Proposition& goal) {
    bound();
    return falsified(scopes_[scope_of(binders)], premises, goal);
}

bool Refuter::falsified(Scope& scope, std::span<const k::Proposition> facts, const k::Proposition& goal) {
    return std::ranges::any_of(scope.valuations, [&](Valuation& valuation) {
        return truth(valuation, goal) == false &&
               std::ranges::all_of(facts, [&](const k::Proposition& fact) { return truth(valuation, fact) == true; });
    });
}

std::vector<std::size_t> Refuter::question_of(std::span<const k::Type> binders, std::span<const k::Proposition> facts,
                                              const k::Proposition& goal) {
    std::vector<std::size_t> question{scope_of(binders), numbered(goal)};
    question.reserve(facts.size() + question.size());
    for (const k::Proposition& fact : facts) {
        question.push_back(numbered(fact));
    }
    return question;
}

const std::expected<k::ArithmeticSystem, k::CoreError>& Refuter::stated(std::vector<std::size_t> question,
                                                                        std::span<const k::Type> binders,
                                                                        std::span<const k::Proposition> facts,
                                                                        const k::Proposition& goal) {
    if (!stated_ || stated_->question != question) {
        stated_ =
            Stated{std::move(question), k::arithmetic_system(context_, facts, goal, k::CoreLimits{}, binders)};
    }
    return stated_->system;
}

const std::expected<k::ArithmeticSystem, k::CoreError>& Refuter::system(std::span<const k::Type> binders,
                                                                        std::span<const k::Proposition> facts,
                                                                        const k::Proposition& goal) {
    bound();
    return stated(question_of(binders, facts, goal), binders, facts, goal);
}

std::optional<k::ArithmeticCertificate> Refuter::refute(std::span<const k::Type> binders,
                                                        std::span<const k::Proposition> facts,
                                                        const k::Proposition& goal) {
    bound();
    const auto [answer, fresh] = answered_.try_emplace(question_of(binders, facts, goal), std::nullopt);
    Scope& scope = scopes_[answer->first.front()];
    if (!fresh || falsified(scope, facts, goal)) {
        return answer->second;
    }
    const auto& system = stated(answer->first, binders, facts, goal);
    if (!system) {
        return std::nullopt;
    }
    refutation::Outcome outcome = refutation::examine(*system);
    if (outcome.solution) {
        std::vector<std::optional<k::Term>> values = values_of(binders, *system, *outcome.solution);
        if (!std::ranges::contains(scope.valuations, values, &Valuation::values)) {
            scope.valuations.push_front(Valuation{std::move(values), {}});
            if (scope.valuations.size() > kMaxValuations) {
                scope.valuations.pop_back();
            }
        }
    }
    answer->second = std::move(outcome.certificate);
    return answer->second;
}

} // namespace cppl::automation
