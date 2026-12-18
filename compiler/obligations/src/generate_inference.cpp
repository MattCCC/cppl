#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "generate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

namespace {

using detail::generation::Body;
using detail::generation::InferredArguments;

// The nodes one reading compares, how deep it goes, and the arguments one
// application leaves out, at most.
constexpr std::size_t kMaxRead = 4096;
constexpr unsigned kMaxReadDepth = 64;
constexpr std::size_t kMaxLeftOut = 32;

} // namespace

// `term`, stated beneath `binders` binders its reader does not stand under,
// stated without them. Absent where it names one of them.
std::optional<kernel::Term> detail::generation::outside_binders(kernel::Term term, std::uint32_t binders) {
    const auto any = kernel::Term::literal(kernel::kBoolean, 0);
    for (; binders > 0; --binders) {
        kernel::Term lowered = kernel::instantiate(term, any);
        if (kernel::shift(lowered, 1) != term)
            return std::nullopt;
        term = std::move(lowered);
    }
    return term;
}

namespace {

// What each quantified variable of a conclusion stands for where that
// conclusion is the goal, read off the shape the two share. A reading is only a
// proposal: what the conclusion states at it is compared with the goal, and the
// kernel checks the elimination.
class Reading {
  public:
    Reading(const kernel::Context& context, std::size_t variables) : context_(context), found_(variables) {}

    void propositions(const kernel::Proposition& stated, const kernel::Proposition& goal, std::uint32_t beneath = 0,
                      unsigned depth = 0) {
        if (!enter(depth))
            return;
        std::visit(
            [&](const auto& from) {
                using Node = std::decay_t<decltype(from)>;
                const auto* to = std::get_if<Node>(&goal.node);
                if (to == nullptr)
                    return;
                if constexpr (std::is_same_v<Node, kernel::Eq>) {
                    if (!(from.type == to->type))
                        return;
                    terms(from.lhs, to->lhs, beneath, depth + 1);
                    terms(from.rhs, to->rhs, beneath, depth + 1);
                    if (!decided()) {
                        normalized(from.lhs, to->lhs, beneath, depth + 1);
                        normalized(from.rhs, to->rhs, beneath, depth + 1);
                    }
                } else if constexpr (std::is_same_v<Node, kernel::Implies>) {
                    propositions(*from.premise, *to->premise, beneath, depth + 1);
                    propositions(*from.conclusion, *to->conclusion, beneath, depth + 1);
                } else if constexpr (std::is_same_v<Node, kernel::And> || std::is_same_v<Node, kernel::Or>) {
                    propositions(*from.left, *to->left, beneath, depth + 1);
                    propositions(*from.right, *to->right, beneath, depth + 1);
                } else if constexpr (std::is_same_v<Node, kernel::Forall> || std::is_same_v<Node, kernel::Exists>) {
                    propositions(*from.body, *to->body, beneath + 1, depth + 1);
                }
            },
            stated.node);
    }

    [[nodiscard]] bool decided() const {
        return std::ranges::all_of(found_, [](const auto& term) { return term.has_value(); });
    }

    // What was read of each variable, the outermost first.
    [[nodiscard]] std::vector<std::optional<kernel::Term>> outermost_first() && {
        std::ranges::reverse(found_);
        return std::move(found_);
    }

  private:
    bool enter(unsigned depth) {
        if (remaining_ == 0 || depth > kMaxReadDepth)
            return false;
        --remaining_;
        return true;
    }

    void normalized(const kernel::Term& stated, const kernel::Term& goal, std::uint32_t beneath, unsigned depth) {
        const auto from = kernel::normalize(context_, stated, kernel::CoreLimits{});
        const auto to = kernel::normalize(context_, goal, kernel::CoreLimits{});
        if (from && to)
            terms(*from, *to, beneath, depth);
    }

    void terms(const kernel::Term& stated, const kernel::Term& goal, std::uint32_t beneath, unsigned depth) {
        if (!enter(depth))
            return;
        if (const auto* variable = std::get_if<kernel::Var>(&stated.node)) {
            const std::uint32_t index = variable->index.value;
            if (index < beneath || index - beneath >= found_.size())
                return;
            std::optional<kernel::Term>& term = found_[index - beneath];
            if (!term)
                term = detail::generation::outside_binders(goal, beneath);
            return;
        }
        std::visit(
            [&](const auto& from) {
                using Node = std::decay_t<decltype(from)>;
                const auto* to = std::get_if<Node>(&goal.node);
                if (to == nullptr)
                    return;
                if constexpr (requires { from.arguments; }) {
                    if constexpr (std::is_same_v<Node, kernel::Call>) {
                        if (!(from.callee == to->callee))
                            return;
                    } else if constexpr (std::is_same_v<Node, kernel::Projection>) {
                        if (!(from.domain == to->domain) || from.index != to->index)
                            return;
                    } else if constexpr (std::is_same_v<Node, kernel::Element>) {
                        if (!(from.domain == to->domain))
                            return;
                    } else {
                        if (from.op != to->op || !(from.type == to->type))
                            return;
                    }
                    for (std::size_t index = 0; index < std::min(from.arguments.size(), to->arguments.size()); ++index)
                        terms(from.arguments[index], to->arguments[index], beneath, depth + 1);
                }
            },
            stated.node);
    }

    const kernel::Context& context_;
    // By de Bruijn index, the innermost variable first.
    std::vector<std::optional<kernel::Term>> found_;
    std::size_t remaining_ = kMaxRead;
};

// What `available` concludes behind `premises` premises, at `terms` for the
// quantifiers met on the way.
kernel::Proposition concluded(kernel::Proposition available, const std::vector<kernel::Term>& terms,
                              std::size_t premises) {
    std::size_t next = 0;
    while (next < terms.size() || premises > 0) {
        std::optional<kernel::Proposition> stated;
        if (const auto* quantified = std::get_if<kernel::Forall>(&available.node);
            quantified != nullptr && next < terms.size()) {
            stated = kernel::instantiate(*quantified->body, terms[next++]);
        } else if (const auto* implication = std::get_if<kernel::Implies>(&available.node);
                   implication != nullptr && premises > 0) {
            stated = *implication->conclusion;
            --premises;
        } else if (const auto* owed = std::get_if<kernel::And>(&available.node); owed != nullptr && premises > 0) {
            stated = *owed->right;
            --premises;
        } else {
            break;
        }
        available = std::move(*stated);
    }
    return available;
}

} // namespace

std::optional<InferredArguments> detail::generation::inferred_arguments(const Body& body,
                                                                        const kernel::Proposition& available,
                                                                        const kernel::Proposition& goal,
                                                                        std::string& reason) {
    const kernel::Proposition* stated = &available;
    std::vector<kernel::Type> variables;
    InferredArguments inferred;
    while (true) {
        if (!variables.empty()) {
            Reading reading(body.context, variables.size());
            reading.propositions(*stated, goal);
            const bool decided = reading.decided();
            const auto found = std::move(reading).outermost_first();
            inferred.terms.clear();
            for (std::size_t position = 0; decided && position < found.size(); ++position) {
                const auto& argument = found[position];
                if (!argument)
                    break;
                const auto type = kernel::type_of(body.context, body.binders, *argument);
                if (!type || !(*type == variables[position]))
                    break;
                inferred.terms.push_back(*argument);
            }
            if (inferred.terms.size() == variables.size()) {
                const kernel::Proposition conclusion = concluded(available, inferred.terms, inferred.premises);
                if (convertible(body.context, conclusion, goal))
                    return inferred;
                reason = "at the arguments the goal decides it concludes " + kernel::describe(conclusion);
            } else {
                const auto undecided =
                    std::ranges::find_if(found, [](const std::optional<kernel::Term>& term) { return !term; });
                if (undecided != found.end()) {
                    reason = "the goal does not decide argument " +
                             std::to_string(std::distance(found.begin(), undecided) + 1) + " of those left out";
                }
            }
        }
        if (const auto* quantified = std::get_if<kernel::Forall>(&stated->node)) {
            if (variables.size() == kMaxLeftOut)
                return std::nullopt;
            variables.push_back(quantified->binder);
            stated = &*quantified->body;
        } else if (const auto* implication = std::get_if<kernel::Implies>(&stated->node)) {
            ++inferred.premises;
            stated = &*implication->conclusion;
        } else if (const auto* owed = std::get_if<kernel::And>(&stated->node); body.partial && owed != nullptr) {
            ++inferred.premises;
            stated = &*owed->right;
        } else {
            return std::nullopt;
        }
    }
}

} // namespace cppl::obligations
