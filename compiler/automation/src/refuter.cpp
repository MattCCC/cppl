#include "refuter.hpp"

#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/refutation/refute.hpp"
#include "evidence_size.hpp"

#include <algorithm>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <numeric>
#include <optional>
#include <ranges>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// The propositions numbered, the answers kept and the nodes the former hold; past any, all are
// forgotten.
constexpr std::size_t kMaxPropositions = std::size_t{1} << 14U;
constexpr std::size_t kMaxAnswers = std::size_t{1} << 15U;
constexpr std::size_t kMaxNumberedNodes = std::size_t{1} << 22U;
// The normal forms kept; past it, all are forgotten.
constexpr std::size_t kMaxNormals = std::size_t{1} << 12U;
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

// The only record observations sampled here are direct fields of a binder.
// A call, an indexed read or another subject must never alias that binder.
const k::Var* subject_of(const k::Projection& projection) {
    return projection.arguments.size() == 1 ? std::get_if<k::Var>(&projection.arguments.front().node) : nullptr;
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

// The constraints and disjunctions of a system's own that a certificate draws
// on: a sum's positions below `stated`, which name the system's constraints
// whatever was added above them, and the disjunction of each case analysis.
void drawn_on(const k::ArithmeticCertificate& certificate, std::size_t stated, std::vector<bool>& constraints,
              std::vector<bool>& disjunctions) {
    if (const auto* sum = std::get_if<k::FarkasSum>(&certificate.node)) {
        for (const auto& [position, multiplier] : sum->multipliers) {
            if (position < stated) {
                constraints[position] = true;
            }
        }
    } else if (const auto* split = std::get_if<k::IntegerSplit>(&certificate.node)) {
        drawn_on(*split->at_most_zero, stated, constraints, disjunctions);
        drawn_on(*split->at_least_one, stated, constraints, disjunctions);
    } else {
        const auto& cases = std::get<k::DisjunctionCases>(certificate.node);
        if (cases.disjunction < disjunctions.size()) {
            disjunctions[cases.disjunction] = true;
        }
        drawn_on(*cases.first, stated, constraints, disjunctions);
        drawn_on(*cases.second, stated, constraints, disjunctions);
    }
}

// Which facts contributed a constraint or disjunction the certificate draws on.
// A system states its facts in order, so a prefix of them says where each one's
// part ends. Only the prefixes that separate drawn parts are built.
class FactsDrawnOn {
  public:
    FactsDrawnOn(Refuter& refuter, std::span<const k::Type> binders, std::span<const k::Proposition> facts,
                 const std::vector<bool>& constraints, const std::vector<bool>& disjunctions)
        : refuter_(refuter),
          binders_(binders),
          facts_(facts),
          constraints_(constraints),
          disjunctions_(disjunctions) {}

    // In the facts' order; empty when a prefix has no system.
    std::vector<std::size_t> indices() {
        // What the system states past the last fact is the goal's.
        if (!collect(0, {}, facts_.size() + 1, {constraints_.size(), disjunctions_.size()})) {
            return {};
        }
        return std::move(drawn_);
    }

  private:
    using End = Refuter::Extent;

    static bool any(const std::vector<bool>& drawn, std::size_t from, std::size_t to) {
        return std::ranges::any_of(std::views::iota(from, to), [&](std::size_t position) { return drawn[position]; });
    }

    bool collect(std::size_t first, End begin, std::size_t last, End end) {
        if (!any(constraints_, begin.constraints, end.constraints) &&
            !any(disjunctions_, begin.disjunctions, end.disjunctions)) {
            return true;
        }
        if (last - first == 1) {
            if (first < facts_.size()) {
                drawn_.push_back(first);
            }
            return true;
        }
        const std::size_t middle = first + (last - first) / 2;
        const auto between = refuter_.extent(binders_, facts_.first(middle));
        return between && collect(first, begin, middle, *between) && collect(middle, *between, last, end);
    }

    Refuter& refuter_;
    std::span<const k::Type> binders_;
    std::span<const k::Proposition> facts_;
    const std::vector<bool>& constraints_;
    const std::vector<bool>& disjunctions_;
    std::vector<std::size_t> drawn_;
};

} // namespace

std::size_t Refuter::Hash::operator()(const k::Proposition& proposition) const {
    std::uint64_t hash = 0;
    mix(hash, proposition);
    return static_cast<std::size_t>(hash);
}

std::uint32_t Refuter::numbered(const k::Proposition& proposition) {
    const auto [entry, fresh] = numbers_.try_emplace(proposition, static_cast<std::uint32_t>(numbers_.size()));
    if (fresh) {
        numbered_nodes_ += proposition_size(proposition, kMaxNumberedNodes);
    }
    return entry->second;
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

// Copy the tree once, then move its subtrees through the substitution.
k::Term Refuter::Valuation::at(k::Term term) const {
    if (const auto* variable = std::get_if<k::Var>(&term.node)) {
        const std::size_t index = variable->index.value;
        if (index < values.size()) {
            if (const auto& value = values[values.size() - 1 - index])
                return *value;
        }
        return term;
    }
    if (const auto* projection = std::get_if<k::Projection>(&term.node)) {
        if (const auto* subject = subject_of(*projection)) {
            if (const auto field = fields.find({subject->index.value, projection->index}); field != fields.end())
                return field->second;
        }
    }
    std::visit(
        [&](auto& node) {
            if constexpr (requires { node.arguments; }) {
                for (k::Term& argument : node.arguments)
                    argument = at(std::move(argument));
            }
        },
        term.node);
    return term;
}

// Equality to a literal suggests a trial input. Even a lossy conversion
// can suggest one, since truth() evaluates the original conversion and
// every premise again. No equality is used as a rewrite or a certificate.
void Refuter::Valuation::sample(const k::Context& context, std::span<const k::Type> binders,
                                const k::Proposition& premise) {
    if (const auto* conjunction = std::get_if<k::And>(&premise.node)) {
        sample(context, binders, *conjunction->left);
        sample(context, binders, *conjunction->right);
        return;
    }
    const auto* equality = std::get_if<k::Eq>(&premise.node);
    if (!equality)
        return;
    const k::Term* target = &equality->lhs;
    const k::Term* source = &equality->rhs;
    if (std::holds_alternative<k::Literal>(target->node))
        std::swap(target, source);
    while (const auto* operation = std::get_if<k::Prim>(&target->node)) {
        if (operation->op != k::PrimOp::Convert || operation->arguments.size() != 1)
            return;
        target = &operation->arguments.front();
    }
    const auto* field = std::get_if<k::Projection>(&target->node);
    const auto* variable = field ? subject_of(*field) : std::get_if<k::Var>(&target->node);
    if (!variable || variable->index.value >= binders.size())
        return;
    const std::size_t position = binders.size() - 1 - variable->index.value;
    const k::Type* type = &binders[position];
    if (field) {
        const auto* product = std::get_if<k::ValueType>(&type->node);
        if (!product || field->domain != *type || field->index >= product->projections.size())
            return;
        type = &product->projections[field->index];
    }
    // A post-state field may be defined by an expression in earlier inputs.
    // Normalize it under this same trial, never under a separate assignment.
    if (!type->is_integer())
        return;
    const auto reduced = k::normalize(context, at(*source), k::CoreLimits{});
    const auto* literal = reduced ? std::get_if<k::Literal>(&reduced->node) : nullptr;
    if (!literal || !k::is_representable(type->integer_type(), literal->value))
        return;
    auto value = k::Term::literal(type->integer_type(), literal->value);
    if (field)
        fields.insert_or_assign(std::pair{variable->index.value, field->index}, std::move(value));
    else
        values[position] = std::move(value);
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
        const auto lhs = k::normalize(context_, valuation.at(equality->lhs), k::CoreLimits{});
        const auto rhs = k::normalize(context_, valuation.at(equality->rhs), k::CoreLimits{});
        const auto* left = lhs ? std::get_if<k::Literal>(&lhs->node) : nullptr;
        const auto* right = rhs ? std::get_if<k::Literal>(&rhs->node) : nullptr;
        if (left != nullptr && right != nullptr) {
            known = left->value == right->value;
        }
    }
    return known;
}

bool Refuter::TermOrder::operator()(const k::Term& lhs, const k::Term& rhs) const {
    return std::is_lt(k::compare(lhs, rhs));
}

std::expected<k::Term, k::CoreError> Refuter::normal(const k::Term& term) {
    if (const auto known = normals_.find(term); known != normals_.end()) {
        return known->second;
    }
    if (normals_.size() >= kMaxNormals) {
        normals_.clear();
    }
    return normals_.emplace(term, k::normalize(context_, term, k::CoreLimits{})).first->second;
}

std::expected<k::ArithmeticSystem, k::CoreError> Refuter::system(std::span<const k::Type> binders,
                                                                 std::span<const k::Proposition> facts,
                                                                 const k::Proposition& goal) {
    return prefix_.system(context_, facts, goal, binders);
}

void Refuter::charge(std::size_t nodes) {
    searched_nodes_ += std::min(nodes, kMaxSearchedNodes);
    if (searched_nodes_ > kMaxSearchedNodes) {
        give_up();
    }
}

void Refuter::bound() {
    if (numbers_.size() >= kMaxPropositions || numbered_nodes_ >= kMaxNumberedNodes ||
        answered_.size() >= kMaxAnswers || extents_.size() >= kMaxAnswers) {
        numbers_.clear();
        numbered_nodes_ = 0;
        scopes_.clear();
        answered_.clear();
        extents_.clear();
        steps_.clear();
        stated_.reset();
        prefix_.clear();
    }
}

bool Refuter::fails(std::span<const k::Type> binders, std::span<const k::Proposition> premises,
                    const k::Proposition& goal) {
    bound();
    Scope& scope = scopes_[scope_of(binders)];
    if (falsified(scope, premises, goal))
        return true;
    if (premises.empty() || binders.empty())
        return false;
    Valuation trial{corner_of(binders, 0), {}};
    for (const auto& fact : premises)
        trial.sample(context_, binders, fact);
    if (trial.fields.empty() && std::ranges::contains(scope.valuations, trial.values, &Valuation::values))
        return false;
    return std::ranges::all_of(premises, [&](const auto& fact) { return truth(trial, fact).value_or(false); }) &&
           truth(trial, goal) == false;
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

// Stating a question reads every fact again, and a search may ask very many,
// so what they come to is bounded for the goal as a whole.
bool Refuter::state(std::span<const k::Proposition> facts, const k::Proposition& goal) {
    stated_nodes_ += proposition_size(goal, kMaxStatedNodes);
    for (const k::Proposition& fact : facts) {
        stated_nodes_ += proposition_size(fact, kMaxStatedNodes);
    }
    if (stated_nodes_ > kMaxStatedNodes) {
        give_up();
    }
    return !given_up_;
}

const std::expected<k::ArithmeticSystem, k::CoreError>& Refuter::stated(std::vector<std::size_t> question,
                                                                        std::span<const k::Type> binders,
                                                                        std::span<const k::Proposition> facts,
                                                                        const k::Proposition& goal) {
    if (!stated_ || stated_->question != question) {
        state(facts, goal);
        stated_ = Stated{std::move(question), prefix_.system(context_, facts, goal, binders)};
    }
    return stated_->system;
}

std::optional<Refuter::Extent> Refuter::extent(std::span<const k::Type> binders,
                                               std::span<const k::Proposition> facts) {
    bound();
    const k::Proposition goal = k::Proposition::falsity();
    const auto [known, fresh] = extents_.try_emplace(question_of(binders, facts, goal), std::nullopt);
    if (fresh && state(facts, goal)) {
        if (const auto system = prefix_.system(context_, facts, goal, binders)) {
            known->second = Extent{system->constraints.size(), system->disjunctions.size()};
        }
    }
    return known->second;
}

std::optional<k::ArithmeticCertificate> Refuter::refute(std::span<const k::Type> binders,
                                                        std::span<const k::Proposition> facts,
                                                        const k::Proposition& goal) {
    if (given_up_) {
        return std::nullopt;
    }
    bound();
    const auto [answer, fresh] = answered_.try_emplace(question_of(binders, facts, goal), std::nullopt);
    Scope& scope = scopes_[answer->first.front()];
    if (!fresh || falsified(scope, facts, goal)) {
        return answer->second;
    }
    if (refutations_left_ == 0) {
        give_up();
        return std::nullopt;
    }
    --refutations_left_;
    const auto& system = stated(answer->first, binders, facts, goal);
    if (!system || given_up_) {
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

// Which constraints a fact states is read from the system of the facts before
// it, which the translation states first and in order; the narrower question
// is searched again, and the wider answer kept if that fails.
std::optional<Refuter::Step> Refuter::step(std::span<const k::Type> binders, std::span<const k::Proposition> facts,
                                           const k::Proposition& goal) {
    bound();
    if (const auto known = steps_.find(question_of(binders, facts, goal)); known != steps_.end()) {
        return known->second;
    }
    auto certificate = refute(binders, facts, goal);
    if (!certificate) {
        return std::nullopt;
    }
    // Each question below may forget the numbers of those before it, so this
    // one is numbered again wherever it is used.
    const auto& system = stated(question_of(binders, facts, goal), binders, facts, goal);
    if (!system) {
        return std::nullopt;
    }
    std::vector<bool> constraints(system->constraints.size(), false);
    std::vector<bool> disjunctions(system->disjunctions.size(), false);
    drawn_on(*certificate, system->constraints.size(), constraints, disjunctions);
    Step step{FactsDrawnOn(*this, binders, facts, constraints, disjunctions).indices(), std::move(*certificate)};
    std::optional<k::ArithmeticCertificate> fewer;
    if (!step.facts.empty() && step.facts.size() < facts.size()) {
        std::vector<k::Proposition> narrowed;
        narrowed.reserve(step.facts.size());
        for (const std::size_t index : step.facts) {
            narrowed.push_back(facts[index]);
        }
        fewer = refute(binders, narrowed, goal);
    }
    if (fewer) {
        step.certificate = std::move(*fewer);
    } else {
        step.facts.resize(facts.size());
        std::iota(step.facts.begin(), step.facts.end(), std::size_t{0});
    }
    return steps_.insert_or_assign(question_of(binders, facts, goal), std::move(step)).first->second;
}

} // namespace cppl::automation
