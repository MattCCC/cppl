#include "model.hpp"

#include "candidates.hpp"
#include "counterexample.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/math_domain.hpp"
#include "model_detail.hpp"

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

using model_detail::begins;
using model_detail::beneath;
using model_detail::holds_table;
using model_detail::kMaxInstances;
using model_detail::part;
using model_detail::record_of;
using model_detail::table_of;

namespace {

// Instances of a quantifier too wide to be evaluated whole (`kMaxInstances`).
// They may refute it, never show it.
constexpr std::size_t kMaxSamples = 16;
constexpr std::size_t kMaxRenamings = 64;
// Values a quantifier is evaluated at beside the regions between them, at most.
constexpr std::size_t kMaxPoints = 64;
// Keys of one set or map a witness of its finiteness lists, at most.
constexpr std::size_t kMaxHeld = 32;

// What comparing each value of `left` with each of `right` answers, where every
// pair answers alike.
std::optional<bool> compared(kernel::PrimOp op, const Region& left, const Region& right) {
    const auto before = [](const Region& one, const Region& other, bool strictly) {
        return one.greatest && other.least && (strictly ? *one.greatest < *other.least : *one.greatest <= *other.least);
    };
    switch (op) {
        case kernel::PrimOp::Less:
        case kernel::PrimOp::LessEqual: {
            const bool strict = op == kernel::PrimOp::Less;
            if (before(left, right, strict)) {
                return true;
            }
            return before(right, left, !strict) ? std::optional(false) : std::nullopt;
        }
        case kernel::PrimOp::Greater:
            return compared(kernel::PrimOp::Less, right, left);
        case kernel::PrimOp::GreaterEqual:
            return compared(kernel::PrimOp::LessEqual, right, left);
        case kernel::PrimOp::Equal:
        case kernel::PrimOp::NotEqual: {
            const bool equal = op == kernel::PrimOp::Equal;
            if (before(left, right, true) || before(right, left, true)) {
                return !equal;
            }
            return before(left, right, false) && before(right, left, false) ? std::optional(equal) : std::nullopt;
        }
        default:
            return std::nullopt;
    }
}

// The set or map a statement of finiteness is about, under the witness and one
// key: `exists w. 0 <= w.0 /\ (forall k. contains(s, k) -> ...) /\ ...`.
const kernel::Term* supported_collection(const kernel::Proposition& body) {
    const auto* stated = std::get_if<kernel::And>(&body.node);
    const auto* parts = stated != nullptr ? std::get_if<kernel::And>(&stated->right->node) : nullptr;
    const auto* covers = parts != nullptr ? std::get_if<kernel::Forall>(&parts->left->node) : nullptr;
    const auto* held = covers != nullptr ? std::get_if<kernel::Implies>(&covers->body->node) : nullptr;
    const auto* present = held != nullptr ? std::get_if<kernel::Eq>(&held->premise->node) : nullptr;
    const auto* entry = present != nullptr ? std::get_if<kernel::Element>(&present->lhs.node) : nullptr;
    const auto* table = entry != nullptr && entry->arguments.size() == 2
                            ? std::get_if<kernel::Projection>(&entry->arguments.front().node)
                            : nullptr;
    return table != nullptr && table->arguments.size() == 1 ? &table->arguments.front() : nullptr;
}

// What `term` converts by conversions that keep every value of `type`, or
// nothing where one of them does not.
const kernel::Term* unconverted(const kernel::Term& term, const kernel::IntType& type) {
    const kernel::Term* read = &term;
    for (const auto* conversion = std::get_if<kernel::Prim>(&read->node);
         conversion != nullptr && conversion->op == kernel::PrimOp::Convert && conversion->arguments.size() == 1;
         conversion = std::get_if<kernel::Prim>(&read->node)) {
        const bool kept =
            kernel::is_unbounded(conversion->type) ||
            (kernel::is_machine(type) && kernel::is_representable(conversion->type, kernel::minimum_value(type)) &&
             kernel::is_representable(conversion->type, kernel::maximum_value(type)));
        if (!kept) {
            return nullptr;
        }
        read = &conversion->arguments.front();
    }
    return read;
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
    if (primitive != nullptr && regions_ > 0) {
        std::optional<Value> alike;
        if (over_region(*primitive, environment, depth, alike)) {
            return alike;
        }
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

std::optional<Region> Model::region_of(const Value& value) {
    if (const auto* region = std::get_if<Region>(&value)) {
        return *region;
    }
    const auto literal = settled(value);
    const auto* integer = literal ? std::get_if<kernel::Literal>(&literal->node) : nullptr;
    return integer != nullptr ? std::optional(Region{integer->value, integer->value}) : std::nullopt;
}

// Whether `operation` is a conversion or a comparison of a region. Then `result`
// is what it makes of every value there, or nothing where they differ.
bool Model::over_region(const kernel::Prim& operation, Environment environment, std::size_t depth,
                        std::optional<Value>& result) {
    const bool converts = operation.op == kernel::PrimOp::Convert && operation.arguments.size() == 1;
    if (!converts && !(kernel::is_comparison(operation.op) && operation.arguments.size() == 2)) {
        return false;
    }
    std::vector<std::optional<Value>> operands;
    for (const kernel::Term& argument : operation.arguments) {
        operands.push_back(value_of(argument, environment, depth));
    }
    if (std::ranges::none_of(operands, [](const std::optional<Value>& operand) {
            return operand && std::holds_alternative<Region>(*operand);
        })) {
        return false;
    }
    result.reset();
    if (converts) {
        const auto& region = std::get<Region>(*operands.front());
        if (kernel::is_unbounded(operation.type) ||
            (region.least && region.greatest && kernel::is_representable(operation.type, *region.least) &&
             kernel::is_representable(operation.type, *region.greatest))) {
            result = operands.front();
        }
        return true;
    }
    const auto left = operands[0] ? region_of(*operands[0]) : std::nullopt;
    const auto right = operands[1] ? region_of(*operands[1]) : std::nullopt;
    if (left && right) {
        if (const auto answer = compared(operation.op, *left, *right)) {
            result = Value{kernel::Term::literal(kernel::kBoolean, *answer ? 1 : 0)};
        }
    }
    return true;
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
        if (const auto* listing = std::get_if<kernel::ValueType>(&existential->binder.node);
            listing != nullptr && listing->identity == source::kMathFiniteSupport) {
            return supported(*existential, environment, depth + 1);
        }
        return quantified(existential->binder, *existential->body, environment, false, depth + 1);
    }
    return Truth::False;
}

// Eq compares canonical values. A source C++ comparison has already used FEq,
// including its NaN and signed-zero rules. Two values with an observation that
// differs are different. That all agree is read as equality only where one is
// chosen to be the other (`same_key`): no observation states it.
Truth Model::same(const Value& left, const Value& right, std::size_t depth) {
    if (depth > limits_.max_depth || steps_ >= limits_.max_steps) {
        return Truth::Unknown;
    }
    ++steps_;
    if (std::holds_alternative<Region>(left) || std::holds_alternative<Region>(right)) {
        const auto first = region_of(left);
        const auto second = region_of(right);
        const auto alike = first && second ? compared(kernel::PrimOp::Equal, *first, *second) : std::nullopt;
        if (!alike) {
            return Truth::Unknown;
        }
        return *alike ? Truth::True : Truth::False;
    }
    const auto* one = std::get_if<Place>(&left);
    const auto* other = std::get_if<Place>(&right);
    if (one != nullptr && other != nullptr) {
        const Place first = resolved(*one);
        const Place second = resolved(*other);
        if (first.at == second.at) {
            return Truth::True;
        }
        bool agree = same_key(first, second);
        const auto differs = [&](std::uint64_t step, const kernel::Type& type) {
            const Truth parts = same(reading_of(part(first, step, type)), reading_of(part(second, step, type)),
                                     depth + 1);
            agree = agree && parts == Truth::True;
            return parts == Truth::False;
        };
        if (const auto* record = record_of(*first.type)) {
            for (std::size_t index = 0; index < record->projections.size(); ++index) {
                if (differs(index, record->projections[index])) {
                    return Truth::False;
                }
            }
            return agree ? Truth::True : Truth::Unknown;
        }
        if (const auto* domain = std::get_if<kernel::IndexedType>(&first.type->node)) {
            for (std::uint64_t index = 0; index < kMaxInstances && index < domain->extent; ++index) {
                if (differs(index, domain->element.front())) {
                    return Truth::False;
                }
            }
            return agree && domain->extent <= kMaxInstances ? Truth::True : Truth::Unknown;
        }
    }
    const auto first = settled(left);
    const auto second = settled(right);
    if (!first || !second) {
        return Truth::Unknown;
    }
    return *first == *second ? Truth::True : Truth::False;
}

Truth Model::quantified(const kernel::Type& binder, const kernel::Proposition& body, Environment environment,
                        bool universal, std::size_t depth) {
    if (!kernel::is_supported(binder)) {
        return Truth::Unknown;
    }
    if (!binder.is_integer()) {
        return over_object(binder, body, environment, universal, depth);
    }
    std::vector<std::optional<Value>> inner(environment.begin(), environment.end());
    inner.emplace_back(std::nullopt);
    return ranged(Ranged{&binder, std::nullopt}, body, inner, universal, depth);
}

// A quantifier over integers is evaluated at each value its body leaves open
// where those are few. Otherwise some are tried, then what lies between them
// whole: one instance is enough to refute a universal and to show an
// existential, and the opposite needs every value. So is a part of an object a
// quantifier ranges over, for all the values its other parts may have. No
// number of floats tried is every one.
Truth Model::ranged(const Ranged& subject, const kernel::Proposition& body, std::vector<std::optional<Value>>& inner,
                    bool universal, std::size_t depth) {
    const Truth settles = universal ? Truth::False : Truth::True;
    const Truth exhausts = universal ? Truth::True : Truth::False;
    const kernel::Type& binder = *subject.type;
    const auto answered = [&](Value value) {
        if (subject.at) {
            return supposing(*subject.at, std::move(value), body, inner, universal, depth);
        }
        inner.back() = std::move(value);
        return truth(body, inner, depth + 1);
    };
    if (!binder.is_integer()) {
        std::vector<kernel::Wide> tried = subject.at ? suggested(*subject.at) : std::vector<kernel::Wide>{};
        for (const kernel::Wide value : candidates_for(binder, literals_, limits_.max_candidates)) {
            offer(tried, binder, value, limits_.max_candidates);
        }
        for (const kernel::Wide value : tried) {
            auto literal = literal_at(binder, value);
            if (literal && answered(Value{std::move(*literal)}) == settles) {
                return settles;
            }
            if (wanted_) {
                break; // something outside is given a value first
            }
        }
        return Truth::Unknown;
    }
    const kernel::IntType& type = binder.integer_type();
    const bool machine = kernel::is_machine(type);
    Range range{machine ? kernel::minimum_value(type) : -kernel::kUnboundedMagnitude,
                machine ? kernel::maximum_value(type) : kernel::kUnboundedMagnitude};

    const std::optional<Place> before = std::exchange(wanted_, std::nullopt);
    narrow(range, subject, body, inner, universal, depth);
    // A bound that is not known yet decides which instances matter. One that is
    // another part of the same object is left out instead: it is given its
    // values inside.
    const bool open = wanted_ && !(subject.at && wanted_->at.binder == subject.at->binder);
    if (before || !open) {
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

    if (subject.at) {
        // The first is what a collection read at the object is asked about.
        std::ranges::stable_sort(instances, {}, [](kernel::Wide value) { return value < 0 ? -value : value; });
    }

    const bool covered = whole || gather(instances, range, inner);
    if (!covered) {
        instances.resize(kMaxPoints);
    }
    Truth result = covered ? exhausts : Truth::Unknown;
    for (const kernel::Wide instance : instances) {
        const Truth value = answered(Value{kernel::Term::literal(type, instance)});
        if (value == settles) {
            return settles;
        }
        if (value == Truth::Unknown) {
            result = Truth::Unknown;
            if (subject.at && wanted_) {
                return result; // something outside is given a value first
            }
        }
    }
    if (whole || result == Truth::Unknown) {
        return result;
    }
    // Then everything between those at once, as far as the body answers alike.
    std::ranges::sort(instances);
    ++regions_;
    for (const Region& region : regions(instances, range, type)) {
        const auto single =
            region.least && region.least == region.greatest ? literal_at(binder, *region.least) : std::nullopt;
        result = answered(single ? Value{*single} : Value{region});
        if (result != exhausts) {
            break;
        }
    }
    --regions_;
    return result;
}

// Where what a body states may change: the literals the goal mentions, the keys
// observed and the values supposed. False where they are too many to try.
bool Model::gather(std::vector<kernel::Wide>& points, const Range& range, Environment environment) const {
    const auto add = [&](const kernel::Term& value) {
        const auto* held = std::get_if<kernel::Literal>(&value.node);
        if (held != nullptr && held->value >= range.least && held->value <= range.greatest &&
            !std::ranges::contains(points, held->value)) {
            points.push_back(held->value);
        }
    };
    for (const kernel::Literal& literal : literals_.integers) {
        add(kernel::Term{literal});
    }
    for (const Key& key : keys_) {
        std::ranges::copy_if(key, std::back_inserter(points), [&](kernel::Wide value) {
            return value >= range.least && value <= range.greatest && !std::ranges::contains(points, value);
        });
    }
    for (const auto& [at, value] : values_) {
        add(value);
    }
    for (const std::optional<Value>& value : environment) {
        if (const auto* literal = value ? std::get_if<kernel::Term>(&*value) : nullptr) {
            add(*literal);
        }
    }
    return points.size() <= kMaxPoints;
}

// What `points`, in order, leave of `range`. An integer of `@Z` may lie past
// the literals there are, so nothing bounds the outermost two.
std::vector<Region> Model::regions(const std::vector<kernel::Wide>& points, const Range& range,
                                   const kernel::IntType& type) {
    const bool unbounded = kernel::is_unbounded(type);
    std::vector<Region> between;
    std::optional<kernel::Wide> least;
    if (!unbounded || range.least != -kernel::kUnboundedMagnitude) {
        least = range.least;
    }
    for (const kernel::Wide point : points) {
        if (!least || *least < point) {
            between.push_back(Region{least, point - 1});
        }
        least = point < kernel::kUnboundedMagnitude ? point + 1 : point;
    }
    if (unbounded && range.greatest == kernel::kUnboundedMagnitude) {
        between.push_back(Region{least, std::nullopt});
    } else if (!least || *least <= range.greatest) {
        between.push_back(Region{least, range.greatest});
    }
    return between;
}

// Whether a set or a map is finite, which its membership states by a sequence
// that lists its keys (compiler/obligations/src/math_collections.hpp). In a
// closed model that is one of the keys supposed held, and the statement is
// evaluated at it.
Truth Model::supported(const kernel::Exists& existential, Environment environment, std::size_t depth) {
    const auto* listing = std::get_if<kernel::ValueType>(&existential.binder.node);
    const kernel::Term* subject = supported_collection(*existential.body);
    if (subject == nullptr || listing == nullptr || listing->projections.size() != 2) {
        return Truth::Unknown;
    }
    const auto* entries = table_of(listing->projections[1]);
    if (entries == nullptr || !entries->projections[0].is_integer()) {
        return Truth::Unknown;
    }
    std::vector<std::optional<Value>> inner(environment.begin(), environment.end());
    inner.insert(inner.end(), 2, std::nullopt);
    const auto found = value_of(*subject, inner, depth);
    const auto* collection = found ? std::get_if<Place>(&*found) : nullptr;
    if (collection == nullptr) {
        return Truth::Unknown;
    }
    Observation members = resolved(*collection).at;
    if (!closed_at(members.binder)) {
        return Truth::Unknown;
    }
    members.path.push_back(0);
    std::vector<Key> held;
    for (const Reading& reading : readings()) {
        if (begins(reading.at, members) && reading.at.path.size() == members.path.size() + 1 &&
            value_of_literal(reading.value) == kernel::Wide{1}) {
            held.push_back(reading.written.back());
        }
    }
    auto listable = parts_of(entries->projections[1]);
    if (held.size() > kMaxHeld || (!held.empty() && !listable)) {
        return Truth::Unknown;
    }
    const std::vector<Part> parts = listable ? std::move(*listable) : std::vector<Part>{};

    const Observation witness{binders_.size() + witnesses_.size(), {}};
    const std::optional<Place> before = wanted_;
    witnesses_.push_back(Witness{&existential.binder, true});
    const Observation size{witness.binder, {0}};
    values_.insert_or_assign(size,
                             kernel::Term::literal(kernel::kMathInteger, static_cast<kernel::Wide>(held.size())));
    std::vector<Observation> made;
    bool complete = true;
    for (std::size_t index = 0; index < held.size(); ++index) {
        made.push_back(Observation{witness.binder, {1, step_of(Key{static_cast<kernel::Wide>(index)})}});
        complete = list(made.back(), parts, held[index]) && complete;
    }
    inner.pop_back();
    inner.back() = Value{Place{witness, &existential.binder}};
    const Truth listed = complete ? truth(*existential.body, inner, depth + 1) : Truth::Unknown;
    for (const Observation& at : made) {
        unlist(at, parts);
    }
    values_.erase(size);
    leave(witness.binder, before);
    return listed == Truth::True ? Truth::True : Truth::Unknown;
}

// Keeps of `range` what the premises in front of a universal body, or the
// conjuncts of an existential one, allow its variable. Outside it the first
// holds whatever it concludes and the second fails.
void Model::narrow(Range& range, const Ranged& subject, const kernel::Proposition& body, Environment environment,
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
                tighten(range, subject, *next, environment, depth);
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

// Whether `term`, under the innermost variable, is what `subject` ranges over,
// or a conversion of it that keeps every one of its values.
bool Model::ranges_over(const kernel::Term& term, const Ranged& subject, Environment environment, std::size_t depth) {
    const kernel::Term* read = unconverted(term, subject.type->integer_type());
    if (read == nullptr) {
        return false;
    }
    if (!subject.at) {
        const auto* variable = std::get_if<kernel::Var>(&read->node);
        return variable != nullptr && variable->index.value == 0;
    }
    if (!std::holds_alternative<kernel::Projection>(read->node) &&
        !std::holds_alternative<kernel::Element>(read->node)) {
        return false;
    }
    const std::optional<Place> before = wanted_;
    const auto value = value_of(*read, environment, depth);
    wanted_ = before;
    const auto* place = value ? std::get_if<Place>(&*value) : nullptr;
    return place != nullptr && resolved(*place).at == *subject.at;
}

void Model::tighten(Range& range, const Ranged& subject, const kernel::Proposition& leaf, Environment environment,
                    std::size_t depth) {
    const auto* equality = std::get_if<kernel::Eq>(&leaf.node);
    if (equality == nullptr) {
        return;
    }
    const auto beside = [&](const kernel::Term& side, const kernel::Term& other) -> std::optional<kernel::Wide> {
        if (!ranges_over(side, subject, environment, depth)) {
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
