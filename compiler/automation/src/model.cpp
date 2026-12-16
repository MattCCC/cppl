#include "model.hpp"

#include "candidates.hpp"
#include "counterexample.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/math_domain.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <limits>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

// Instances of a nested quantifier evaluated, and elements of two arrays
// compared, at most. A range of no more than these is evaluated whole.
constexpr std::size_t kMaxInstances = 64;
// Instances of one whose range is longer. They may refute it, never show it.
constexpr std::size_t kMaxSamples = 16;
constexpr std::size_t kMaxRenamings = 64;

// The signature of a value whose every projection is an observation of it. A
// lookup of a mathematical collection is observed at its keys instead.
const kernel::ValueType* record_of(const kernel::Type& type) {
    const auto* record = std::get_if<kernel::ValueType>(&type.node);
    return record != nullptr && record->identity != source::kMathLookup ? record : nullptr;
}

bool begins(const Observation& at, const Observation& with) {
    return at.binder == with.binder && at.path.size() >= with.path.size() &&
           std::equal(with.path.begin(), with.path.end(), at.path.begin());
}

Place part(const Place& whole, std::uint64_t step, const kernel::Type& type) {
    Place place{whole.at, &type};
    place.at.path.push_back(step);
    return place;
}

// Whether `term` is the innermost variable, of `type`, or a conversion of it
// that keeps every one of its values.
bool is_bound_variable(const kernel::Term& term, kernel::IntType type) {
    if (const auto* variable = std::get_if<kernel::Var>(&term.node)) {
        return variable->index.value == 0;
    }
    const auto* conversion = std::get_if<kernel::Prim>(&term.node);
    if (conversion == nullptr || conversion->op != kernel::PrimOp::Convert || conversion->arguments.size() != 1) {
        return false;
    }
    const bool kept =
        kernel::is_unbounded(conversion->type) ||
        (kernel::is_machine(type) && kernel::is_representable(conversion->type, kernel::minimum_value(type)) &&
         kernel::is_representable(conversion->type, kernel::maximum_value(type)));
    return kept && is_bound_variable(conversion->arguments.front(), type);
}

bool is_comparison_of_two(const kernel::Term& operation) {
    if (const auto* primitive = std::get_if<kernel::Prim>(&operation.node)) {
        return kernel::is_comparison(primitive->op) && primitive->arguments.size() == 2;
    }
    const auto* floating = std::get_if<kernel::FloatPrim>(&operation.node);
    return floating != nullptr && floating->arguments.size() == 2 && kernel::yields_boolean(floating->op);
}

} // namespace

Model::Model(const kernel::Context& context, const std::vector<const kernel::Type*>& binders, const Literals& literals,
             const CounterexampleLimits& limits)
    : context_(context),
      binders_(binders),
      literals_(literals),
      limits_(limits) {
    core_.max_normalization_steps = limits.steps_per_normalization;
    variables_.reserve(binders.size());
    for (std::size_t binder = 0; binder < binders.size(); ++binder) {
        variables_.emplace_back(variable(binder));
    }
}

Truth Model::evaluate(const kernel::Proposition& proposition, std::size_t scope) {
    wanted_.reset();
    return truth(proposition, Environment(variables_).first(std::min(scope, variables_.size())), 0);
}

bool Model::assign(const Place& place, kernel::Wide value) {
    auto literal = literal_at(*place.type, value);
    Observation at = resolved(place).at;
    if (!literal || touched(at)) {
        return false;
    }
    values_.emplace(at, std::move(*literal));
    trail_.push_back(std::move(at));
    return true;
}

bool Model::settle(const kernel::Proposition& equation, std::size_t scope) {
    const auto* equality = std::get_if<kernel::Eq>(&equation.node);
    if (equality == nullptr) {
        return false;
    }
    const auto environment = Environment(variables_).first(std::min(scope, variables_.size()));
    const auto left = value_of(equality->lhs, environment, 0);
    const auto right = value_of(equality->rhs, environment, 0);
    return left && right && (bind(*left, *right) || bind(*right, *left));
}

void Model::undo(std::size_t mark) {
    while (trail_.size() > mark) {
        values_.erase(trail_.back());
        aliases_.erase(trail_.back());
        trail_.pop_back();
    }
}

std::optional<Place> Model::unsettled(const kernel::Term& term) {
    const auto value = value_of(term, variables_, 0);
    const auto* place = value ? std::get_if<Place>(&*value) : nullptr;
    if (place == nullptr) {
        return std::nullopt;
    }
    Place found = resolved(*place);
    if (values_.contains(found.at)) {
        return std::nullopt;
    }
    return found;
}

kernel::Term Model::term_of(const Place& place) const {
    const kernel::Type* type = binders_[place.at.binder];
    kernel::Term term =
        kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(binders_.size() - 1 - place.at.binder)});
    for (const std::uint64_t step : place.at.path) {
        if (const auto* record = record_of(*type)) {
            term = kernel::Term::project(*type, static_cast<std::uint32_t>(step), std::move(term));
            type = &record->projections[step];
        } else {
            const auto index = kernel::Term::literal(kernel::IntType{64, kernel::Signedness::Unsigned}, step);
            const auto& domain = std::get<kernel::IndexedType>(type->node);
            term = kernel::Term::element(*type, std::move(term), index);
            type = &domain.element.front();
        }
    }
    return term;
}

std::vector<Reading> Model::readings() const {
    std::vector<Reading> read;
    for (const auto& [at, value] : values_) {
        read.push_back(Reading{at, type_at(at), value});
    }
    // One supposed equal to another reads as it does.
    for (const auto& [at, place] : aliases_) {
        if (const auto value = values_.find(resolved(place).at); value != values_.end()) {
            read.push_back(Reading{at, place.type, value->second});
        }
    }
    std::ranges::sort(read, {}, &Reading::at);
    return read;
}

const std::vector<kernel::Wide>& Model::suggested(const Observation& at) const {
    static const std::vector<kernel::Wide> none;
    const auto found = suggestions_.find(at);
    return found == suggestions_.end() ? none : found->second;
}

const kernel::Type* Model::type_at(const Observation& at) const {
    const kernel::Type* type = binders_[at.binder];
    for (const std::uint64_t step : at.path) {
        const auto* record = record_of(*type);
        type =
            record != nullptr ? &record->projections[step] : &std::get<kernel::IndexedType>(type->node).element.front();
    }
    return type;
}

Place Model::resolved(Place place) const {
    for (std::size_t renaming = 0; !aliases_.empty() && renaming < kMaxRenamings; ++renaming) {
        const auto alias =
            std::ranges::find_if(aliases_, [&](const auto& entry) { return begins(place.at, entry.first); });
        if (alias == aliases_.end()) {
            break;
        }
        Observation target = alias->second.at;
        target.path.insert(target.path.end(),
                           place.at.path.begin() + static_cast<std::ptrdiff_t>(alias->first.path.size()),
                           place.at.path.end());
        place.at = std::move(target);
    }
    return place;
}

// Whether something is supposed of a part of what `at` observes.
bool Model::touched(const Observation& at) const {
    const auto within = [&](const auto& entry) {
        return begins(entry.first, at);
    };
    return std::ranges::any_of(values_, within) || std::ranges::any_of(aliases_, within);
}

// Makes `open`, where it is an observation nothing is supposed of, what `known`
// is. Two observations become one, so each part of either is the same part of
// the other.
bool Model::bind(const Value& open, const Value& known) {
    const auto* found = std::get_if<Place>(&open);
    if (found == nullptr) {
        return false;
    }
    const Place place = resolved(*found);
    if (touched(place.at)) {
        return false;
    }
    if (place.type->is_integer() || place.type->is_float()) {
        if (const auto value = settled(known)) {
            const auto held = value_of_literal(*value);
            return held && assign(place, *held);
        }
    }
    const auto* other = std::get_if<Place>(&known);
    if (other == nullptr) {
        return false;
    }
    Place target = resolved(*other);
    if (begins(target.at, place.at) || begins(place.at, target.at)) {
        return false;
    }
    aliases_.emplace(place.at, std::move(target));
    trail_.push_back(place.at);
    return true;
}

std::optional<kernel::Term> Model::settled(const Value& value) {
    if (const auto* literal = std::get_if<kernel::Term>(&value)) {
        return *literal;
    }
    Place place = resolved(std::get<Place>(value));
    if (const auto known = values_.find(place.at); known != values_.end()) {
        return known->second;
    }
    if (!wanted_ && (place.type->is_integer() || place.type->is_float())) {
        wanted_ = std::move(place);
    }
    return std::nullopt;
}

std::optional<Model::Value> Model::value_of(const kernel::Term& term, Environment environment, std::size_t depth) {
    if (depth > limits_.max_depth || steps_ >= limits_.max_steps) {
        return std::nullopt;
    }
    ++steps_;
    return std::visit(
        [&](const auto& node) -> std::optional<Value> {
            using Node = std::decay_t<decltype(node)>;
            if constexpr (std::is_same_v<Node, kernel::Var>) {
                const std::size_t index = node.index.value;
                if (index >= environment.size()) {
                    return std::nullopt;
                }
                return environment[environment.size() - 1 - index];
            } else if constexpr (std::is_same_v<Node, kernel::Literal> || std::is_same_v<Node, kernel::FloatLiteral>) {
                return Value{term};
            } else if constexpr (std::is_same_v<Node, kernel::Projection>) {
                return projected(node, environment, depth + 1);
            } else if constexpr (std::is_same_v<Node, kernel::Element>) {
                return element_of(node, environment, depth + 1);
            } else if constexpr (std::is_same_v<Node, kernel::Call>) {
                return applied(node, environment, depth + 1);
            } else {
                return computed(term, node.arguments, environment, depth + 1);
            }
        },
        term.node);
}

std::optional<kernel::Term> Model::literal_of(const kernel::Term& term, Environment environment, std::size_t depth) {
    const auto value = value_of(term, environment, depth);
    return value ? settled(*value) : std::nullopt;
}

std::optional<Model::Value> Model::projected(const kernel::Projection& projection, Environment environment,
                                             std::size_t depth) {
    if (projection.arguments.size() != 1) {
        return std::nullopt;
    }
    const auto subject = value_of(projection.arguments.front(), environment, depth);
    const auto* place = subject ? std::get_if<Place>(&*subject) : nullptr;
    const auto* record = place != nullptr ? record_of(*place->type) : nullptr;
    if (record == nullptr || projection.index >= record->projections.size()) {
        return std::nullopt;
    }
    return Value{part(*place, projection.index, record->projections[projection.index])};
}

// An element past the extent is some value, and which one is not stated, so
// nothing is supposed of it.
std::optional<Model::Value> Model::element_of(const kernel::Element& element, Environment environment,
                                              std::size_t depth) {
    if (element.arguments.size() != 2) {
        return std::nullopt;
    }
    const auto subject = value_of(element.arguments.front(), environment, depth);
    const auto* place = subject ? std::get_if<Place>(&*subject) : nullptr;
    const auto* domain = place != nullptr ? std::get_if<kernel::IndexedType>(&place->type->node) : nullptr;
    const auto index = literal_of(element.arguments.back(), environment, depth);
    const auto* position = index ? std::get_if<kernel::Literal>(&index->node) : nullptr;
    if (domain == nullptr || domain->element.size() != 1 || position == nullptr || position->value < 0 ||
        position->value >= domain->extent || position->value > std::numeric_limits<std::uint64_t>::max()) {
        return std::nullopt;
    }
    return Value{part(*place, static_cast<std::uint64_t>(position->value), domain->element.front())};
}

std::optional<Model::Value> Model::applied(const kernel::Call& call, Environment environment, std::size_t depth) {
    const kernel::Definition* definition = context_.lookup(call.callee);
    if (definition == nullptr || definition->parameters.size() != call.arguments.size()) {
        return std::nullopt;
    }
    std::vector<std::optional<Value>> arguments;
    arguments.reserve(call.arguments.size());
    for (const kernel::Term& argument : call.arguments) {
        arguments.push_back(value_of(argument, environment, depth));
    }
    return value_of(definition->body, arguments, depth);
}

std::optional<Model::Value> Model::computed(const kernel::Term& operation, const std::vector<kernel::Term>& arguments,
                                            Environment environment, std::size_t depth) {
    const auto* primitive = std::get_if<kernel::Prim>(&operation.node);
    // Only the branch a selection takes is evaluated.
    if (primitive != nullptr && primitive->op == kernel::PrimOp::Select && arguments.size() == 3) {
        const auto condition = literal_of(arguments.front(), environment, depth);
        const auto* chosen = condition ? std::get_if<kernel::Literal>(&condition->node) : nullptr;
        if (chosen == nullptr) {
            return std::nullopt;
        }
        return value_of(chosen->value != 0 ? arguments[1] : arguments[2], environment, depth);
    }
    std::vector<std::optional<kernel::Term>> operands;
    operands.reserve(arguments.size());
    for (const kernel::Term& argument : arguments) {
        operands.push_back(literal_of(argument, environment, depth));
    }
    if (!std::ranges::all_of(operands, [](const auto& operand) { return operand.has_value(); })) {
        if (is_comparison_of_two(operation)) {
            suggest(arguments[0], operands[1], environment, depth);
            suggest(arguments[1], operands[0], environment, depth);
        }
        return std::nullopt;
    }
    std::vector<kernel::Term> literals;
    literals.reserve(operands.size());
    for (auto& operand : operands) {
        if (operand) {
            literals.push_back(std::move(*operand));
        }
    }
    if (primitive != nullptr) {
        return folded(kernel::Term::primitive(primitive->op, primitive->type, std::move(literals)));
    }
    const auto& floating = std::get<kernel::FloatPrim>(operation.node);
    return folded(kernel::Term::float_primitive(floating.op, floating.type, std::move(literals)));
}

// What the kernel's own normalizer makes of an operation on literals.
std::optional<Model::Value> Model::folded(const kernel::Term& operation) {
    if (normalizations_ >= limits_.max_normalizations) {
        return std::nullopt;
    }
    ++normalizations_;
    std::expected<kernel::Term, kernel::CoreError> normal = kernel::normalize(context_, operation, core_);
    if (!normal || !value_of_literal(*normal)) {
        return std::nullopt;
    }
    return Value{std::move(*normal)};
}

// A comparison of an observation with a value says where its answer changes:
// at that value or beside it.
void Model::suggest(const kernel::Term& open, const std::optional<kernel::Term>& known, Environment environment,
                    std::size_t depth) {
    const auto beside = known ? value_of_literal(*known) : std::nullopt;
    if (!beside) {
        return;
    }
    const kernel::Term* inner = &open;
    for (const auto* conversion = std::get_if<kernel::Prim>(&inner->node);
         conversion != nullptr && conversion->op == kernel::PrimOp::Convert && conversion->arguments.size() == 1;
         conversion = std::get_if<kernel::Prim>(&inner->node)) {
        inner = &conversion->arguments.front();
    }
    const auto value = value_of(*inner, environment, depth);
    const auto* found = value ? std::get_if<Place>(&*value) : nullptr;
    if (found == nullptr || !(found->type->is_integer() || found->type->is_float())) {
        return;
    }
    const Place place = resolved(*found);
    if (values_.contains(place.at)) {
        return;
    }
    auto& suggestions = suggestions_[place.at];
    offer(suggestions, *place.type, *beside, limits_.max_candidates);
    if (*beside > -kernel::kUnboundedMagnitude) {
        offer(suggestions, *place.type, *beside - 1, limits_.max_candidates);
    }
    if (*beside < kernel::kUnboundedMagnitude) {
        offer(suggestions, *place.type, *beside + 1, limits_.max_candidates);
    }
}

Truth Model::truth(const kernel::Proposition& proposition, Environment environment, std::size_t depth) {
    if (depth > limits_.max_depth) {
        return Truth::Unknown;
    }
    if (const auto* equality = std::get_if<kernel::Eq>(&proposition.node)) {
        const auto left = value_of(equality->lhs, environment, depth + 1);
        const auto right = value_of(equality->rhs, environment, depth + 1);
        if (!left || !right) {
            return Truth::Unknown;
        }
        const Truth agree = same(*left, *right, depth + 1);
        if (agree == Truth::Unknown) {
            suggest(equality->lhs, settled(*right), environment, depth + 1);
            suggest(equality->rhs, settled(*left), environment, depth + 1);
        }
        return agree;
    }
    if (const auto* implication = std::get_if<kernel::Implies>(&proposition.node)) {
        const Truth premise = truth(*implication->premise, environment, depth + 1);
        if (premise == Truth::False) {
            return Truth::True;
        }
        const Truth conclusion = truth(*implication->conclusion, environment, depth + 1);
        if (conclusion == Truth::True) {
            return Truth::True;
        }
        return premise == Truth::True && conclusion == Truth::False ? Truth::False : Truth::Unknown;
    }
    if (const auto* conjunction = std::get_if<kernel::And>(&proposition.node)) {
        const Truth left = truth(*conjunction->left, environment, depth + 1);
        if (left == Truth::False) {
            return Truth::False;
        }
        const Truth right = truth(*conjunction->right, environment, depth + 1);
        if (right == Truth::False) {
            return Truth::False;
        }
        return left == Truth::True && right == Truth::True ? Truth::True : Truth::Unknown;
    }
    if (const auto* disjunction = std::get_if<kernel::Or>(&proposition.node)) {
        const Truth left = truth(*disjunction->left, environment, depth + 1);
        if (left == Truth::True) {
            return Truth::True;
        }
        const Truth right = truth(*disjunction->right, environment, depth + 1);
        if (right == Truth::True) {
            return Truth::True;
        }
        return left == Truth::False && right == Truth::False ? Truth::False : Truth::Unknown;
    }
    if (const auto* universal = std::get_if<kernel::Forall>(&proposition.node)) {
        return quantified(universal->binder, *universal->body, environment, true, depth + 1);
    }
    if (const auto* existential = std::get_if<kernel::Exists>(&proposition.node)) {
        return quantified(existential->binder, *existential->body, environment, false, depth + 1);
    }
    return Truth::False;
}

// Eq compares canonical values. A source C++ comparison has already used FEq,
// including its NaN and signed-zero rules. Two values with an observation that
// differs are different. That all agree is not read as equality, which no
// observation states.
Truth Model::same(const Value& left, const Value& right, std::size_t depth) {
    if (depth > limits_.max_depth || steps_ >= limits_.max_steps) {
        return Truth::Unknown;
    }
    ++steps_;
    const auto* one = std::get_if<Place>(&left);
    const auto* other = std::get_if<Place>(&right);
    if (one != nullptr && other != nullptr) {
        const Place first = resolved(*one);
        const Place second = resolved(*other);
        if (first.at == second.at) {
            return Truth::True;
        }
        const auto differs = [&](std::uint64_t step, const kernel::Type& type) {
            return same(Value{part(first, step, type)}, Value{part(second, step, type)}, depth + 1) == Truth::False;
        };
        if (const auto* record = record_of(*first.type)) {
            for (std::size_t index = 0; index < record->projections.size(); ++index) {
                if (differs(index, record->projections[index])) {
                    return Truth::False;
                }
            }
            return Truth::Unknown;
        }
        if (const auto* domain = std::get_if<kernel::IndexedType>(&first.type->node)) {
            for (std::uint64_t index = 0; index < kMaxInstances && index < domain->extent; ++index) {
                if (differs(index, domain->element.front())) {
                    return Truth::False;
                }
            }
            return Truth::Unknown;
        }
    }
    const auto first = settled(left);
    const auto second = settled(right);
    if (!first || !second) {
        return Truth::Unknown;
    }
    return *first == *second ? Truth::True : Truth::False;
}

// A quantifier over integers is evaluated at each value its body leaves open
// where those are few. Otherwise some are tried: one instance is enough to
// refute a universal and to show an existential, and none of them is enough
// for the opposite.
Truth Model::quantified(const kernel::Type& binder, const kernel::Proposition& body, Environment environment,
                        bool universal, std::size_t depth) {
    const Truth settles = universal ? Truth::False : Truth::True;
    const Truth exhausts = universal ? Truth::True : Truth::False;
    if (!binder.is_integer() || !kernel::is_supported(binder)) {
        return Truth::Unknown;
    }
    const kernel::IntType& type = binder.integer_type();
    const bool machine = kernel::is_machine(type);
    Range range{machine ? kernel::minimum_value(type) : -kernel::kUnboundedMagnitude,
                machine ? kernel::maximum_value(type) : kernel::kUnboundedMagnitude};

    std::vector<std::optional<Value>> inner(environment.begin(), environment.end());
    inner.emplace_back(std::nullopt);
    const std::optional<Place> before = std::exchange(wanted_, std::nullopt);
    narrow(range, type, body, inner, universal, depth);
    // A bound that is not known yet decides which instances matter.
    const bool open = wanted_.has_value();
    if (before) {
        wanted_ = before;
    }
    if (open) {
        return Truth::Unknown;
    }
    if (range.least > range.greatest) {
        return exhausts;
    }

    const auto span =
        static_cast<kernel::WideUnsigned>(range.greatest) - static_cast<kernel::WideUnsigned>(range.least);
    const bool whole = span < kMaxInstances;
    std::vector<kernel::Wide> instances;
    if (whole) {
        for (kernel::Wide offset = 0; offset <= static_cast<kernel::Wide>(span); ++offset) {
            instances.push_back(range.least + offset);
        }
    } else {
        for (const kernel::Wide edge : {range.least, range.least + 1, range.greatest, range.greatest - 1}) {
            offer(instances, binder, edge, kMaxSamples);
        }
        std::ranges::copy_if(
            candidates_for(binder, literals_, kMaxSamples), std::back_inserter(instances), [&](kernel::Wide value) {
                return value >= range.least && value <= range.greatest && !std::ranges::contains(instances, value);
            });
    }

    Truth result = whole ? exhausts : Truth::Unknown;
    for (const kernel::Wide instance : instances) {
        inner.back() = Value{kernel::Term::literal(type, instance)};
        const Truth value = truth(body, inner, depth + 1);
        if (value == settles) {
            return settles;
        }
        if (value == Truth::Unknown) {
            result = Truth::Unknown;
        }
    }
    return result;
}

// Keeps of `range` what the premises in front of a universal body, or the
// conjuncts of an existential one, allow its variable. Outside it the first
// holds whatever it concludes and the second fails.
void Model::narrow(Range& range, const kernel::IntType& type, const kernel::Proposition& body, Environment environment,
                   bool universal, std::size_t depth) {
    const auto within = [&](const kernel::Proposition& stated) {
        std::vector<const kernel::Proposition*> pending{&stated};
        while (!pending.empty()) {
            const kernel::Proposition* next = pending.back();
            pending.pop_back();
            if (const auto* conjunction = std::get_if<kernel::And>(&next->node)) {
                pending.push_back(&*conjunction->right);
                pending.push_back(&*conjunction->left);
            } else {
                tighten(range, type, *next, environment, depth);
            }
        }
    };
    if (!universal) {
        within(body);
        return;
    }
    const kernel::Proposition* current = &body;
    while (const auto* implication = std::get_if<kernel::Implies>(&current->node)) {
        within(*implication->premise);
        current = &*implication->conclusion;
    }
}

void Model::tighten(Range& range, const kernel::IntType& type, const kernel::Proposition& leaf, Environment environment,
                    std::size_t depth) {
    const auto* equality = std::get_if<kernel::Eq>(&leaf.node);
    if (equality == nullptr) {
        return;
    }
    const auto beside = [&](const kernel::Term& side, const kernel::Term& other) -> std::optional<kernel::Wide> {
        if (!is_bound_variable(side, type)) {
            return std::nullopt;
        }
        const auto value = literal_of(other, environment, depth);
        return value ? value_of_literal(*value) : std::nullopt;
    };
    const auto at_least = [&](kernel::Wide value) {
        range.least = std::max(range.least, value);
    };
    const auto at_most = [&](kernel::Wide value) {
        range.greatest = std::min(range.greatest, value);
    };
    // Where the next value is not stated, the bound is left one wider.
    const auto above = [](kernel::Wide value) {
        return value < kernel::kUnboundedMagnitude ? value + 1 : value;
    };
    const auto below = [](kernel::Wide value) {
        return value > -kernel::kUnboundedMagnitude ? value - 1 : value;
    };

    auto value = beside(equality->lhs, equality->rhs);
    if (!value) {
        value = beside(equality->rhs, equality->lhs);
    }
    if (value) {
        at_least(*value);
        at_most(*value);
        return;
    }
    const auto* comparison = std::get_if<kernel::Prim>(&equality->lhs.node);
    const auto* stated = std::get_if<kernel::Literal>(&equality->rhs.node);
    if (comparison == nullptr || stated == nullptr || stated->type != kernel::kBoolean ||
        !is_comparison_of_two(equality->lhs)) {
        return;
    }
    const bool holds = stated->value != 0;
    bool reversed = false;
    value = beside(comparison->arguments[0], comparison->arguments[1]);
    if (!value) {
        value = beside(comparison->arguments[1], comparison->arguments[0]);
        reversed = true;
    }
    if (!value) {
        return;
    }
    switch (comparison->op) {
        case kernel::PrimOp::Equal:
        case kernel::PrimOp::NotEqual:
            if (holds == (comparison->op == kernel::PrimOp::Equal)) {
                at_least(*value);
                at_most(*value);
            }
            return;
        case kernel::PrimOp::Less:
        case kernel::PrimOp::LessEqual:
        case kernel::PrimOp::Greater:
        case kernel::PrimOp::GreaterEqual: {
            const bool strict =
                (comparison->op == kernel::PrimOp::Less || comparison->op == kernel::PrimOp::Greater) == holds;
            const bool upward =
                (comparison->op == kernel::PrimOp::Less || comparison->op == kernel::PrimOp::LessEqual) == holds;
            // The variable is below the value where it stands on the left of
            // `<` and the comparison holds, and above it once either changes.
            if (upward != reversed) {
                at_most(strict ? below(*value) : *value);
            } else {
                at_least(strict ? above(*value) : *value);
            }
            return;
        }
        default:
            return;
    }
}

} // namespace cppl::automation
