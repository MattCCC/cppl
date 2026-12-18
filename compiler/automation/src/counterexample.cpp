#include "counterexample.hpp"

#include "candidates.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/readable.hpp"
#include "cppl/refutation/refute.hpp"
#include "cppl/source/math_domain.hpp"
#include "model.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

// Conclusions of one goal searched apart, at most.
constexpr std::size_t kMaxConclusions = 16;
// Facts of the linear part of a search. The kernel admits more; the rest only
// misses a suggestion.
constexpr std::size_t kMaxFacts = 192;

// A premise on the way to a goal's conclusion, with the number of variables
// quantified before it.
struct Premise {
    const kernel::Proposition* proposition = nullptr;
    std::size_t scope = 0;
};

// The way from a goal to one conclusion: every variable quantified on it,
// outermost first, and every premise supposed, each conjunct apart.
struct Spine {
    std::vector<const kernel::Type*> binders;
    std::vector<Premise> premises;
    const kernel::Proposition* conclusion = nullptr;
};

void suppose(Spine& spine, const kernel::Proposition& premise) {
    std::vector<const kernel::Proposition*> pending{&premise};
    while (!pending.empty()) {
        const kernel::Proposition* next = pending.back();
        pending.pop_back();
        if (const auto* conjunction = std::get_if<kernel::And>(&next->node)) {
            pending.push_back(&*conjunction->right);
            pending.push_back(&*conjunction->left);
        } else {
            spine.premises.push_back(Premise{next, spine.binders.size()});
        }
    }
}

Spine extended(Spine spine, const kernel::Proposition& goal) {
    const kernel::Proposition* current = &goal;
    while (true) {
        if (const auto* quantified = std::get_if<kernel::Forall>(&current->node)) {
            spine.binders.push_back(&quantified->binder);
            current = &*quantified->body;
        } else if (const auto* implication = std::get_if<kernel::Implies>(&current->node)) {
            suppose(spine, *implication->premise);
            current = &*implication->conclusion;
        } else {
            spine.conclusion = current;
            return spine;
        }
    }
}

// The ways beneath `spine` that end at no conjunction: a conjunction is false
// where either of its sides is.
void collect_spines(Spine spine, std::vector<Spine>& found) {
    const auto* conjunction = std::get_if<kernel::And>(&spine.conclusion->node);
    if (conjunction == nullptr || found.size() >= kMaxConclusions) {
        found.push_back(std::move(spine));
        return;
    }
    collect_spines(extended(spine, *conjunction->left), found);
    collect_spines(extended(std::move(spine), *conjunction->right), found);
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

// Whether every term of the goal is well typed. A goal that is not is never
// evaluated: what the normalizer makes of an ill-typed term says nothing about
// the goal.
bool well_typed(const kernel::Context& context, std::vector<kernel::Type>& locals, const kernel::Proposition& root,
                const kernel::CoreLimits& limits, std::size_t depth) {
    if (depth == 0) {
        return false;
    }
    if (const auto* equality = std::get_if<kernel::Eq>(&root.node)) {
        const auto left = kernel::type_of(context, locals, equality->lhs, limits);
        const auto right = kernel::type_of(context, locals, equality->rhs, limits);
        return left && right && *left == equality->type && *right == equality->type;
    }
    const auto both = [&](const kernel::Proposition& left, const kernel::Proposition& right) {
        return well_typed(context, locals, left, limits, depth - 1) &&
               well_typed(context, locals, right, limits, depth - 1);
    };
    const auto beneath = [&](const kernel::Type& binder, const kernel::Proposition& body) {
        if (!kernel::is_supported(binder)) {
            return false;
        }
        locals.push_back(binder);
        const bool typed = well_typed(context, locals, body, limits, depth - 1);
        locals.pop_back();
        return typed;
    };
    if (const auto* implication = std::get_if<kernel::Implies>(&root.node)) {
        return both(*implication->premise, *implication->conclusion);
    }
    if (const auto* conjunction = std::get_if<kernel::And>(&root.node)) {
        return both(*conjunction->left, *conjunction->right);
    }
    if (const auto* disjunction = std::get_if<kernel::Or>(&root.node)) {
        return both(*disjunction->left, *disjunction->right);
    }
    if (const auto* universal = std::get_if<kernel::Forall>(&root.node)) {
        return beneath(universal->binder, *universal->body);
    }
    if (const auto* existential = std::get_if<kernel::Exists>(&root.node)) {
        return beneath(existential->binder, *existential->body);
    }
    return true;
}

// Every combination of the candidates of a goal's variables, outermost first.
// What is already decided by the outer ones is not tried again with each
// choice of the others.
class Enumeration {
  public:
    Enumeration(const kernel::Context& context, const Spine& spine, const Literals& literals,
                const CounterexampleLimits& limits)
        : spine_(spine),
          limits_(limits),
          model_(context, spine.binders, literals, limits) {
        candidates_.reserve(spine.binders.size());
        for (const kernel::Type* binder : spine.binders) {
            candidates_.push_back(candidates_for(*binder, literals, limits.max_candidates));
        }
        trim(candidates_, limits.max_assignments);
    }

    std::optional<std::vector<Reading>> search() {
        return refute(0) ? std::optional(model_.readings()) : std::nullopt;
    }

  private:
    // What the goal evaluates to where the variables are as they are supposed.
    Truth verdict() {
        bool supposed = true;
        for (const Premise& premise : spine_.premises) {
            const Truth holds = model_.evaluate(*premise.proposition, premise.scope);
            if (holds == Truth::False) {
                return Truth::True;
            }
            supposed = supposed && holds == Truth::True;
        }
        const Truth conclusion = model_.evaluate(*spine_.conclusion, spine_.binders.size());
        return conclusion == Truth::False && !supposed ? Truth::Unknown : conclusion;
    }

    bool refute(std::size_t binder) {
        const Truth goal = verdict();
        const bool last = binder == spine_.binders.size();
        if (last || goal != Truth::Unknown) {
            ++assignments_;
        }
        if (goal == Truth::False) {
            for (; binder < spine_.binders.size(); ++binder) {
                model_.assign(model_.variable(binder), candidates_[binder].front());
            }
            return true;
        }
        if (last || goal == Truth::True) {
            return false;
        }
        for (const kernel::Wide value : candidates_[binder]) {
            if (assignments_ >= limits_.max_assignments || model_.exhausted()) {
                return false;
            }
            const std::size_t mark = model_.mark();
            if (model_.assign(model_.variable(binder), value) && refute(binder + 1)) {
                return true;
            }
            model_.undo(mark);
        }
        return false;
    }

    const Spine& spine_;
    const CounterexampleLimits& limits_;
    Model model_;
    std::vector<std::vector<kernel::Wide>> candidates_;
    std::size_t assignments_ = 0;
};

// A search that chooses a value only where a premise or the conclusion needs
// one, in that order. An equation that leaves one value gives it, a premise
// that fails ends the choice that led to it, and a solution of the linear part
// of the premises and the failed conclusion is tried before anything else.
class Guided {
  public:
    Guided(const kernel::Context& context, const Spine& spine, const Literals& literals,
           const CounterexampleLimits& limits)
        : context_(context),
          spine_(spine),
          literals_(literals),
          limits_(limits),
          model_(context, spine.binders, literals, limits) {
        binders_.reserve(spine.binders.size());
        for (const kernel::Type* binder : spine.binders) {
            binders_.push_back(*binder);
        }
        for (const Premise& premise : spine.premises) {
            state(
                kernel::shift(*premise.proposition, static_cast<std::uint32_t>(spine.binders.size() - premise.scope)));
        }
        refute_linearly(*spine.conclusion);
    }

    std::optional<std::vector<Reading>> search() {
        std::vector<const Premise*> open;
        open.reserve(spine_.premises.size());
        for (const Premise& premise : spine_.premises) {
            open.push_back(&premise);
        }
        // The fewer values are tried at each choice, the more choices are
        // reached, so the search starts narrow and widens.
        for (const std::size_t width : {std::size_t{3}, std::size_t{12}, limits_.max_candidates}) {
            width_ = width;
            nodes_ = 0;
            narrowed_ = false;
            if (solve(open, nullptr)) {
                return model_.readings();
            }
            if (!narrowed_ || model_.exhausted()) {
                break;
            }
        }
        return std::nullopt;
    }

    // Whether what was found holds only where no set or map holds a key that
    // nothing is supposed of.
    [[nodiscard]] bool closed() const {
        return closed_;
    }

  private:
    using Solution = std::map<Observation, kernel::Wide>;

    void state(kernel::Proposition fact) {
        const auto* equality = std::get_if<kernel::Eq>(&fact.node);
        if (equality == nullptr || !equality->type.is_integer() || facts_.size() >= kMaxFacts) {
            return;
        }
        const std::array<kernel::Proposition, 1> alone{std::move(fact)};
        if (kernel::arithmetic_system(context_, alone, kernel::Proposition::falsity(), kernel::CoreLimits{},
                                      binders_)) {
            facts_.push_back(alone.front());
        }
    }

    // What fails where the conclusion does. A disjunction fails where each of
    // its sides does; a test states the other answer.
    void refute_linearly(const kernel::Proposition& conclusion) {
        if (const auto* disjunction = std::get_if<kernel::Or>(&conclusion.node)) {
            refute_linearly(*disjunction->left);
            refute_linearly(*disjunction->right);
            return;
        }
        const auto* equality = std::get_if<kernel::Eq>(&conclusion.node);
        if (equality == nullptr || !equality->type.is_integer()) {
            return;
        }
        const auto* answer = std::get_if<kernel::Literal>(&equality->rhs.node);
        if (answer != nullptr && answer->type == kernel::kBoolean) {
            state(kernel::Proposition::equality(equality->type, equality->lhs,
                                                kernel::Term::literal(kernel::kBoolean, answer->value == 0 ? 1 : 0)));
        } else if (kernel::arithmetic_system(context_, {}, conclusion, kernel::CoreLimits{}, binders_)) {
            refuted_ = &conclusion;
        }
    }

    // Values the linear part allows, nothing where none was found, and whether
    // it allows none at all.
    Solution solution(bool& impossible) {
        Solution values;
        if (solved_ >= limits_.max_solutions) {
            return values;
        }
        ++solved_;
        std::vector<kernel::Proposition> facts = facts_;
        for (const Reading& reading : model_.readings()) {
            if (!reading.type->is_integer() || facts.size() >= kMaxFacts) {
                continue;
            }
            if (auto term = model_.term_of(Place{reading.at, reading.type})) {
                facts.push_back(kernel::Proposition::equality(*reading.type, std::move(*term), reading.value));
            }
        }
        const auto system =
            kernel::arithmetic_system(context_, facts, refuted_ != nullptr ? *refuted_ : kernel::Proposition::falsity(),
                                      kernel::CoreLimits{}, binders_);
        if (!system) {
            return values;
        }
        const refutation::Outcome outcome = refutation::examine(*system);
        impossible = outcome.certificate.has_value();
        if (!outcome.solution || outcome.solution->size() != system->variables.size()) {
            return values;
        }
        for (std::size_t index = 0; index < system->variables.size(); ++index) {
            const kernel::ArithmeticVariable& variable = system->variables[index];
            if (variable.role != kernel::VariableRole::Value) {
                continue;
            }
            if (const auto place = model_.unsettled(variable.term)) {
                values.emplace(place->at, (*outcome.solution)[index]);
            }
        }
        return values;
    }

    // Whether every open premise holds and the conclusion fails where no
    // collection holds a key nothing is supposed of. Otherwise `lacking` is an
    // observation that could decide it, and the model stays open.
    bool closes(const std::vector<const Premise*>& open, std::optional<Place>& lacking) {
        model_.close(true);
        bool refuted = true;
        for (const Premise* premise : open) {
            const Truth holds = model_.evaluate(*premise->proposition, premise->scope);
            if (holds != Truth::True) {
                refuted = false;
            }
            if (holds == Truth::Unknown && !lacking) {
                lacking = model_.wanted();
            }
        }
        const Truth conclusion = model_.evaluate(*spine_.conclusion, spine_.binders.size());
        if (conclusion == Truth::Unknown && !lacking) {
            lacking = model_.wanted();
        }
        refuted = refuted && conclusion == Truth::False;
        closed_ = refuted;
        model_.close(refuted);
        return refuted;
    }

    bool solve(std::vector<const Premise*> open, const Solution* known) {
        if (nodes_ >= limits_.max_nodes) {
            return false;
        }
        ++nodes_;
        const std::size_t entered = model_.mark();
        const auto fail = [&] {
            model_.undo(entered);
            return false;
        };
        std::optional<Place> next;
        for (bool moved = true; moved;) {
            moved = false;
            next.reset();
            model_.forget_suggestions();
            std::vector<const Premise*> remaining;
            for (const Premise* premise : open) {
                const Truth holds = model_.evaluate(*premise->proposition, premise->scope);
                if (holds == Truth::False) {
                    return fail();
                }
                if (holds == Truth::True) {
                    continue;
                }
                remaining.push_back(premise);
                const std::optional<Place> wanted = model_.wanted();
                if (model_.settle(*premise->proposition, premise->scope)) {
                    moved = true;
                } else if (!wanted && !model_.tabled()) {
                    return fail(); // no choice decides it
                } else if (wanted && (!next || (model_.is_membership(next->at) && !model_.is_membership(wanted->at)))) {
                    next = wanted;
                }
            }
            open = std::move(remaining);
        }
        const Truth conclusion = model_.evaluate(*spine_.conclusion, spine_.binders.size());
        if (conclusion == Truth::False && open.empty()) {
            return true;
        }
        const std::optional<Place> asked = conclusion == Truth::Unknown ? model_.wanted() : std::nullopt;
        if (conclusion == Truth::True || (conclusion == Truth::Unknown && !asked && !model_.tabled())) {
            return fail();
        }
        if (model_.tabled()) {
            // What a collection holds is chosen last: closing the model
            // settles every key that nothing needs to be held.
            std::optional<Place> lacking;
            if (closes(open, lacking)) {
                return true;
            }
            if (lacking) {
                next = lacking;
            } else if (asked && (!next || model_.is_membership(next->at))) {
                next = asked;
            }
        }
        if (!next) {
            next = asked;
        }
        if (!next) {
            return fail();
        }

        bool impossible = false;
        const Solution found = known != nullptr ? *known : solution(impossible);
        if (impossible) {
            return fail();
        }
        const auto preferred = found.find(next->at);
        for (const kernel::Wide value : choices(*next, preferred != found.end() ? &preferred->second : nullptr)) {
            if (model_.exhausted()) {
                break;
            }
            const std::size_t mark = model_.mark();
            if (!model_.assign(*next, value)) {
                continue;
            }
            const bool follows = preferred != found.end() && preferred->second == value;
            if (solve(open, follows ? &found : nullptr)) {
                return true;
            }
            model_.undo(mark);
        }
        return fail();
    }

    // The values tried at one observation: the solution's, those it was
    // compared with, then those any is tried at.
    std::vector<kernel::Wide> choices(const Place& place, const kernel::Wide* preferred) {
        // A key no collection holds was tried when the model was closed.
        if (model_.is_membership(place.at)) {
            return {1, 0};
        }
        std::vector<kernel::Wide> values;
        const std::size_t most = limits_.max_candidates;
        if (preferred != nullptr) {
            offer(values, *place.type, *preferred, most);
        }
        for (const kernel::Wide value : model_.suggested(place.at)) {
            offer(values, *place.type, value, most);
        }
        for (const kernel::Wide value : candidates_for(*place.type, literals_, most)) {
            offer(values, *place.type, value, most);
        }
        if (values.size() > width_) {
            values.resize(width_);
            narrowed_ = true;
        }
        return values;
    }

    const kernel::Context& context_;
    const Spine& spine_;
    const Literals& literals_;
    const CounterexampleLimits& limits_;
    Model model_;
    std::vector<kernel::Type> binders_;
    std::vector<kernel::Proposition> facts_;
    const kernel::Proposition* refuted_ = nullptr;
    std::size_t width_ = 0;
    std::size_t nodes_ = 0;
    std::size_t solved_ = 0;
    bool narrowed_ = false;
    bool closed_ = false;
};

// A key as C++ initializes a value of `type`: `3`, `1.5`, or `{3, {4, 5}}` for an
// object. `next` is the first of its parts not written yet.
std::string displayed_key(const kernel::Type& type, const Key& key, std::size_t& next) {
    if (type.is_integer() || type.is_float()) {
        const auto literal = next < key.size() ? literal_at(type, key[next]) : std::nullopt;
        ++next;
        if (!literal) {
            return "?";
        }
        return type.is_integer() ? kernel::describe(key[next - 1]) : kernel::describe(*literal);
    }
    const auto* record = std::get_if<kernel::ValueType>(&type.node);
    const auto* domain = std::get_if<kernel::IndexedType>(&type.node);
    std::string text = "{";
    const auto add = [&](const kernel::Type& part) {
        text += (text.size() > 1 ? ", " : "") + displayed_key(part, key, next);
    };
    if (record != nullptr) {
        std::ranges::for_each(record->projections, add);
    } else if (domain != nullptr) {
        // An element with no parts leaves `next` where it is, and has no end of
        // its own to stop at.
        for (kernel::Wide index = 0; index < domain->extent && next < key.size(); ++index) {
            add(domain->element.front());
        }
    }
    return text + "}";
}

// `x`, `x.count`, `x.cells[3]` and `at(x, 3)`: a variable, a part of it, an
// element of that one and what a collection holds at a key.
std::string displayed(std::string name, const kernel::Type& type, const Reading& reading,
                      const obligations::Observations& observations) {
    const kernel::Type* current = &type;
    std::string_view read_by;
    for (std::size_t position = 0; position < reading.at.path.size(); ++position) {
        const std::uint64_t step = reading.at.path[position];
        const auto* record = std::get_if<kernel::ValueType>(&current->node);
        if (record == nullptr) {
            name = obligations::observed(observations, name, *current, step);
            current = &std::get<kernel::IndexedType>(current->node).element.front();
            continue;
        }
        const auto domain = source::math_domain(record->identity);
        if (domain == source::MathDomain::Lookup) {
            std::size_t next = 0;
            const std::string key = displayed_key(record->projections.front(), reading.written[position], next);
            if (read_by.empty()) {
                name.append("[").append(key).append("]");
            } else {
                name.insert(0, "(").insert(0, read_by).append(", ").append(key).append(")");
            }
            current = &record->projections.back();
            continue;
        }
        if (!source::is_math_collection(record->identity)) {
            name = obligations::observed(observations, name, *current, step);
        } else if (domain == source::MathDomain::Sequence && step == 0) {
            name.insert(0, "size(").append(")");
        } else {
            read_by = domain != source::MathDomain::Sequence && step == 0 ? "contains" : "at";
        }
        current = &record->projections[step];
    }
    return name;
}

Counterexample reported(const Spine& spine, const std::vector<Reading>& readings, const std::vector<std::string>& names,
                        const obligations::Observations& observations) {
    Counterexample counterexample;
    for (const Reading& reading : readings) {
        const std::size_t binder = reading.at.binder;
        counterexample.assignments.push_back(Assignment{
            displayed(obligations::binder_name(names, binder), *spine.binders[binder], reading, observations),
            *reading.type, value_of_literal(reading.value).value_or(0)});
    }
    return counterexample;
}

} // namespace

std::optional<Counterexample> find_counterexample(const kernel::Context& context, const kernel::Proposition& goal,
                                                  const std::vector<std::string>& names,
                                                  const CounterexampleLimits& limits,
                                                  const obligations::Observations& observations) {
    const Spine spine = extended({}, goal);
    kernel::CoreLimits core;
    core.max_normalization_steps = limits.steps_per_normalization;
    std::vector<kernel::Type> locals;
    if (spine.binders.size() > limits.max_binders || !well_typed(context, locals, goal, core, limits.max_depth)) {
        return std::nullopt;
    }
    Literals literals;
    collect_literals(goal, literals);

    const bool scalars = std::ranges::all_of(
        spine.binders, [](const kernel::Type* binder) { return binder->is_integer() || binder->is_float(); });
    if (scalars && spine.binders.size() <= limits.max_enumerated_binders) {
        if (const auto found = Enumeration(context, spine, literals, limits).search()) {
            return reported(spine, *found, names, observations);
        }
    }
    std::vector<Spine> conclusions;
    collect_spines(spine, conclusions);
    const auto shared = [&](std::size_t budget) {
        return (budget + conclusions.size() - 1) / conclusions.size();
    };
    CounterexampleLimits share = limits;
    share.max_nodes = shared(limits.max_nodes);
    share.max_solutions = shared(limits.max_solutions);
    share.max_normalizations = shared(limits.max_normalizations / 4);
    share.max_steps = shared(limits.max_steps / 4);
    for (const Spine& conclusion : conclusions) {
        Guided guided(context, conclusion, literals, share);
        if (const auto found = guided.search()) {
            Counterexample counterexample = reported(conclusion, *found, names, observations);
            counterexample.closed = guided.closed();
            return counterexample;
        }
    }
    return std::nullopt;
}

std::string Assignment::displayed_value() const {
    if (type.is_integer()) {
        return kernel::describe(value);
    }
    const auto term = literal_at(type, value);
    return term ? kernel::describe(*term) : "unknown";
}

std::string describe(const Counterexample& counterexample) {
    std::string text = "the goal is false";
    for (std::size_t index = 0; index < counterexample.assignments.size(); ++index) {
        const Assignment& assignment = counterexample.assignments[index];
        text += index == 0 ? " when " : ", ";
        text += assignment.name + " = " + assignment.displayed_value();
    }
    if (counterexample.closed) {
        text += counterexample.assignments.empty() ? " when no set or map holds a key"
                                                   : ", where no set or map holds another key";
    }
    return text;
}

} // namespace cppl::automation
