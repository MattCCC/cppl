#include "candidates.hpp"
#include "counterexample.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/math_domain.hpp"
#include "model.hpp"
#include "model_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

using model_detail::begins;
using model_detail::beneath;
using model_detail::holds_table;
using model_detail::part;
using model_detail::record_of;
using model_detail::table_of;

namespace {

constexpr std::size_t kMaxRenamings = 64;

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
    tabled_ = std::ranges::any_of(binders, [](const kernel::Type* binder) { return holds_table(*binder); });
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

std::optional<kernel::Term> Model::term_of(const Place& place) const {
    const kernel::Type* type = binders_[place.at.binder];
    kernel::Term term =
        kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(binders_.size() - 1 - place.at.binder)});
    for (const std::uint64_t step : place.at.path) {
        if (const auto* table = table_of(*type)) {
            const Key& key = keys_[step];
            auto literal = key.size() == 1 ? literal_at(table->projections[0], key.front()) : std::nullopt;
            if (!literal) {
                return std::nullopt;
            }
            term = kernel::Term::element(*type, std::move(term), std::move(*literal));
        } else if (record_of(*type) != nullptr) {
            term = kernel::Term::project(*type, static_cast<std::uint32_t>(step), std::move(term));
        } else {
            const auto index = kernel::Term::literal(kernel::IntType{64, kernel::Signedness::Unsigned}, step);
            term = kernel::Term::element(*type, std::move(term), index);
        }
        type = &beneath(*type, step);
    }
    return term;
}

std::vector<Reading> Model::readings() const {
    std::vector<Reading> read;
    read.reserve(values_.size() + aliases_.size());
    for (const auto& [at, value] : values_) {
        read.push_back(Reading{at, type_at(at), value, written(at)});
    }
    // One supposed equal to another reads as it does.
    for (const auto& [at, place] : aliases_) {
        if (const auto value = values_.find(resolved(place).at); value != values_.end()) {
            read.push_back(Reading{at, place.type, value->second, written(at)});
        }
    }
    std::ranges::sort(read, [](const Reading& one, const Reading& other) {
        return one.at.binder != other.at.binder ? one.at.binder < other.at.binder
                                                : std::ranges::lexicographical_compare(one.written, other.written);
    });
    return read;
}

std::vector<Key> Model::written(const Observation& at) const {
    std::vector<Key> steps;
    steps.reserve(at.path.size());
    const kernel::Type* type = type_at(Observation{at.binder, {}});
    for (const std::uint64_t step : at.path) {
        steps.push_back(table_of(*type) != nullptr ? keys_[step] : Key{static_cast<kernel::Wide>(step)});
        type = &beneath(*type, step);
    }
    return steps;
}

// Whether `at` is the table of which keys a set or a map holds.
bool Model::is_membership_table(const Observation& at) const {
    if (at.path.empty() || at.path.back() != 0) {
        return false;
    }
    Observation owner = at;
    owner.path.pop_back();
    const auto* collection = std::get_if<kernel::ValueType>(&type_at(owner)->node);
    const auto family = collection != nullptr ? source::math_domain(collection->identity) : source::MathDomain::None;
    return family == source::MathDomain::Set || family == source::MathDomain::Map;
}

bool Model::is_membership(const Observation& at) const {
    if (at.path.size() < 2) {
        return false;
    }
    Observation table = at;
    table.path.pop_back();
    return is_membership_table(table);
}

// Whether something is supposed of what `table`, read at integers, answers at
// one of `keys`.
bool Model::supposed_within(const Observation& table, const Region& keys) const {
    const auto within = [&](const auto& entry) {
        if (!begins(entry.first, table) || entry.first.path.size() == table.path.size()) {
            return false;
        }
        return std::ranges::any_of(keys_[entry.first.path[table.path.size()]], [&](kernel::Wide key) {
            return (!keys.least || key >= *keys.least) && (!keys.greatest || key <= *keys.greatest);
        });
    };
    return std::ranges::any_of(values_, within) || std::ranges::any_of(aliases_, within);
}

// Whether the collections of one variable hold no key nothing is supposed of.
bool Model::closed_at(std::size_t binder) const {
    return binder < binders_.size() ? closed_ : witnesses_[binder - binders_.size()].closed;
}

// Whether two objects with the same parts are one. Nothing observed says so,
// and it is so where one was chosen to be a key supposed of a collection and
// the other is such a key too, or a value of the goal's own variables.
bool Model::same_key(const Place& one, const Place& other) const {
    const auto chosen = [&](const Place& place) {
        return place.at.binder >= binders_.size() && witnesses_[place.at.binder - binders_.size()].exact;
    };
    const auto supposed = [&](const Place& place) {
        return place.at.binder < binders_.size() || chosen(place);
    };
    return (chosen(one) || chosen(other)) && supposed(one) && supposed(other);
}

// `place`, or where it lies while it is taken over a range at once.
Model::Value Model::reading_of(Place place) const {
    if (!spans_.empty()) {
        if (const auto span = spans_.find(resolved(place).at); span != spans_.end()) {
            return Value{span->second};
        }
    }
    return Value{std::move(place)};
}

std::uint64_t Model::step_of(const Key& key) {
    const auto found = std::ranges::find(keys_, key);
    if (found != keys_.end()) {
        return static_cast<std::uint64_t>(found - keys_.begin());
    }
    keys_.push_back(key);
    return keys_.size() - 1;
}

const std::vector<kernel::Wide>& Model::suggested(const Observation& at) const {
    static const std::vector<kernel::Wide> none;
    const auto found = suggestions_.find(at);
    return found == suggestions_.end() ? none : found->second;
}

const kernel::Type* Model::type_at(const Observation& at) const {
    const kernel::Type* type =
        at.binder < binders_.size() ? binders_[at.binder] : witnesses_[at.binder - binders_.size()].type;
    for (const std::uint64_t step : at.path) {
        type = &beneath(*type, step);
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
    const auto* observed = std::get_if<Place>(&value);
    if (observed == nullptr) {
        return std::nullopt;
    }
    Place place = resolved(*observed);
    if (const auto known = values_.find(place.at); known != values_.end()) {
        return known->second;
    }
    if (closed_at(place.at.binder) && is_membership(place.at)) {
        return kernel::Term::literal(kernel::kBoolean, 0);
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
    return reading_of(part(*place, projection.index, record->projections[projection.index]));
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
    if (place != nullptr && table_of(*place->type) != nullptr) {
        return entry_of(*place, element.arguments.back(), environment, depth);
    }
    const auto* domain = place != nullptr ? std::get_if<kernel::IndexedType>(&place->type->node) : nullptr;
    const auto index = literal_of(element.arguments.back(), environment, depth);
    const auto* position = index ? std::get_if<kernel::Literal>(&index->node) : nullptr;
    if (domain == nullptr || domain->element.size() != 1 || position == nullptr || position->value < 0 ||
        position->value >= domain->extent || position->value > std::numeric_limits<std::uint64_t>::max()) {
        return std::nullopt;
    }
    return reading_of(part(*place, static_cast<std::uint64_t>(position->value), domain->element.front()));
}

// What a collection's table answers at `key`. In a closed model a set or a map
// holds no key nothing is supposed of, so none of a region without one and none
// that is every other key.
std::optional<Model::Value> Model::entry_of(const Place& table, const kernel::Term& key, Environment environment,
                                            std::size_t depth) {
    const auto at = value_of(key, environment, depth);
    if (!at) {
        return std::nullopt;
    }
    const kernel::ValueType& signature = *table_of(*table.type);
    const auto* keys = std::get_if<Region>(&*at);
    const bool fresh = is_fresh(*at);
    if (keys != nullptr || fresh) {
        const Place answers = resolved(table);
        if (closed_at(answers.at.binder) && is_membership_table(answers.at) &&
            (fresh || !supposed_within(answers.at, *keys))) {
            return Value{kernel::Term::literal(kernel::kBoolean, 0)};
        }
        if (keys != nullptr) {
            return std::nullopt;
        }
    }
    const auto key_read = key_of(*at, signature.projections[0]);
    if (!key_read) {
        return std::nullopt;
    }
    const Place entry = part(table, step_of(*key_read), signature.projections[1]);
    if (is_certain(*at)) {
        return reading_of(entry);
    }
    // Another object with the parts of a key supposed need not be that key.
    // Where none is, the entry is still to be supposed, and then it is.
    if (touched(entry.at) || touched(resolved(entry).at)) {
        return std::nullopt;
    }
    auto absent = settled(Value{entry});
    return absent ? std::optional<Value>(std::move(*absent)) : std::nullopt;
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

} // namespace cppl::automation
