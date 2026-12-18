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
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

using model_detail::begins;
using model_detail::kMaxInstances;
using model_detail::part;
using model_detail::record_of;
using model_detail::table_of;

namespace {

// Instances of a quantifier too wide to be evaluated whole (`kMaxInstances`).
// They may refute it, never show it.
constexpr std::size_t kMaxSamples = 16;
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
    const bool compares = kernel::is_comparison(operation.op) && operation.arguments.size() == 2;
    if (!converts && !compares) {
        return false;
    }
    std::vector<std::optional<Value>> operands;
    operands.reserve(operation.arguments.size());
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
        const auto& operand = operands.front();
        if (!operand) {
            return true;
        }
        const auto& region = std::get<Region>(*operand);
        if (kernel::is_unbounded(operation.type) ||
            (region.least && region.greatest && kernel::is_representable(operation.type, *region.least) &&
             kernel::is_representable(operation.type, *region.greatest))) {
            result = operands.front();
        }
        return true;
    }
    const auto& lhs = operands[0];
    const auto& rhs = operands[1];
    const auto left = lhs ? region_of(*lhs) : std::nullopt;
    const auto right = rhs ? region_of(*rhs) : std::nullopt;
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
void Model::suggest_near(const kernel::Term& open, kernel::Wide beside, Environment environment, std::size_t depth) {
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
    offer(suggestions, *place.type, beside, limits_.max_candidates);
    if (beside > -kernel::kUnboundedMagnitude) {
        offer(suggestions, *place.type, beside - 1, limits_.max_candidates);
    }
    if (beside < kernel::kUnboundedMagnitude) {
        offer(suggestions, *place.type, beside + 1, limits_.max_candidates);
    }
}

// SPEC: CEX-001, CEX-002. Search near inverse images of comparisons.
// Every choice goes back through the original operation, including
// conversions, truncation and wrap. None of these guesses decides truth.
void Model::suggest(const kernel::Term& open, const std::optional<kernel::Term>& known, Environment environment,
                    std::size_t depth) {
    const auto beside = known ? value_of_literal(*known) : std::nullopt;
    if (!beside || depth >= limits_.max_depth)
        return;
    const auto* operation = std::get_if<kernel::Prim>(&open.node);
    if (!operation || operation->op == kernel::PrimOp::Convert) {
        suggest_near(open, *beside, environment, depth);
        return;
    }
    const auto op = operation->op;
    const auto& arguments = operation->arguments;
    if (arguments.size() != 2 || !kernel::is_machine(operation->type) ||
        (op != kernel::PrimOp::MulWrap && op != kernel::PrimOp::MulFits && op != kernel::PrimOp::Quotient))
        return;

    const auto operand = [&](const kernel::Term& term) -> std::optional<kernel::Wide> {
        const auto value = literal_of(term, environment, depth + 1);
        const auto* integer = value ? std::get_if<kernel::Literal>(&value->node) : nullptr;
        return integer && integer->type == operation->type ? std::optional(integer->value) : std::nullopt;
    };
    const auto left = operand(arguments[0]);
    const auto right = operand(arguments[1]);
    const auto magnitude = [](kernel::Wide value) {
        return value < 0 ? -value : value;
    };
    const auto try_near = [&](std::size_t position, kernel::Wide value) {
        suggest_near(arguments[position], value, environment, depth + 1);
    };
    const auto product = [&](kernel::Wide target) {
        if (left || right) {
            const auto factor = left ? *left : *right;
            if (factor != 0)
                try_near(left ? 1 : 0, kernel::divide(target, factor));
            return;
        }
        // The root and its neighbours cover a repeated operand.
        // For two unknown factors try one here and the other once
        // the first has been assigned. A machine target has at most
        // 64 bits, so every intermediate square fits in Wide.
        kernel::Wide low = 0;
        kernel::Wide high = kernel::Wide{1} << 32;
        while (low + 1 < high) {
            const auto middle = (low + high) >> 1;
            if (middle * middle <= magnitude(target))
                low = middle;
            else
                high = middle;
        }
        for (std::size_t index = 0; index < arguments.size(); ++index) {
            try_near(index, low);
            try_near(index, -low);
        }
    };
    if (op == kernel::PrimOp::MulFits) {
        product(kernel::maximum_value(operation->type));
        product(kernel::minimum_value(operation->type));
        return;
    }
    if (!kernel::is_representable(operation->type, *beside))
        return;
    if (op == kernel::PrimOp::MulWrap) {
        product(*beside);
        return;
    }
    // n/d == q changes at the ends of the interval for q. A
    // prospective numerator outside the machine range can be
    // skipped. Check before multiplying even for two u64 values.
    const auto quotient = [&](kernel::Wide q) {
        if (left && q != 0)
            try_near(1, kernel::divide(*left, q));
        if (right && *right != 0 && magnitude(q) <= kernel::divide(kernel::kUnboundedMagnitude, magnitude(*right)))
            try_near(0, q * *right);
    };
    quotient(*beside);
    if (*beside >= 0)
        quotient(*beside + 1);
    if (*beside <= 0)
        quotient(*beside - 1);
}

Truth Model::truth(const kernel::Proposition& proposition, Environment environment, std::size_t depth) {
    if (depth > limits_.max_depth) {
        return Truth::Unknown;
    }
    if (const auto* equality = std::get_if<kernel::Eq>(&proposition.node)) {
        const auto left = value_of(equality->lhs, environment, depth + 1);
        const auto right = value_of(equality->rhs, environment, depth + 1);
        if (!left || !right) {
            // A direct equality can have an unevaluated operation
            // on either side while the other is already a literal.
            if (right)
                suggest(equality->lhs, settled(*right), environment, depth + 1);
            if (left)
                suggest(equality->rhs, settled(*left), environment, depth + 1);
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
            const Truth parts =
                same(reading_of(part(first, step, type)), reading_of(part(second, step, type)), depth + 1);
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
    const bool open = wanted_ && (!subject.at || wanted_->at.binder != subject.at->binder);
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
    values_.insert_or_assign(size, kernel::Term::literal(kernel::kMathInteger, static_cast<kernel::Wide>(held.size())));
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
