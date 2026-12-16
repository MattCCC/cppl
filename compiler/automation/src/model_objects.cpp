// Nested quantifiers over an object, an array, a float or a collection.
//
// Such a variable has too many values to try and, for an object, no literal to
// try it at. Its body reads it only through its parts, though, so it is
// observed as the goal's own variables are (model.hpp): nothing is supposed of
// it until the body needs a part, and then that part is taken over its range as
// an integer quantifier takes its variable. What the body answers with the rest
// left open it answers whatever the rest is.
//
// A collection read at the variable tells the keys supposed of it from every
// other value. So the body is evaluated at each of those keys, and once where
// the variable is none of them, which a closed collection then does not hold.
// Two objects with the same parts may still be two: the parts are all a goal
// observes, not all an object is. One is a key supposed of a collection only
// where it was chosen to be.

#include "candidates.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/math_domain.hpp"
#include "model.hpp"
#include "model_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

using model_detail::beneath;
using model_detail::holds_table;
using model_detail::record_of;
using model_detail::table_of;

namespace {

// Parts of one object a key is told apart by, at most.
constexpr std::size_t kMaxParts = 32;
// Values one quantifier over an object is evaluated at, those nested in it
// included, at most.
constexpr std::size_t kMaxSplits = 4096;

// Whether `type` has more values than `count`.
bool has_more_than(const kernel::Type& type, std::size_t count) {
    if (!type.is_integer()) {
        return type.is_float();
    }
    const kernel::IntType& integer = type.integer_type();
    return kernel::is_unbounded(integer) || integer.width >= 32 || (std::uint64_t{1} << integer.width) > count;
}

} // namespace

// Every scalar an object of `type` holds, or nothing where it holds a
// collection or too many of them to list.
std::optional<std::vector<Model::Part>> Model::parts_of(const kernel::Type& type) {
    std::vector<Part> parts;
    std::vector<Part> pending{Part{{}, &type}};
    for (std::size_t visited = 0; !pending.empty(); ++visited) {
        Part next = std::move(pending.back());
        pending.pop_back();
        if (next.type->is_integer() || next.type->is_float()) {
            parts.push_back(std::move(next));
            continue;
        }
        const auto* record = record_of(*next.type);
        const auto* domain = std::get_if<kernel::IndexedType>(&next.type->node);
        if ((record == nullptr && domain == nullptr) || (domain != nullptr && domain->extent > kMaxParts)) {
            return std::nullopt;
        }
        const std::size_t count =
            record != nullptr ? record->projections.size() : static_cast<std::size_t>(domain->extent);
        if (visited > kMaxParts * kMaxParts || parts.size() + pending.size() + count > kMaxParts) {
            return std::nullopt;
        }
        for (std::size_t step = count; step > 0; --step) {
            Part below{next.path, &beneath(*next.type, step - 1)};
            below.path.push_back(step - 1);
            pending.push_back(std::move(below));
        }
    }
    return parts;
}

// The key `value`, of `type`, is told apart by. Where a part of it is not known
// there is none, and that part is wanted.
std::optional<Key> Model::key_of(const Value& value, const kernel::Type& type) {
    Key key;
    const auto reads = [&](const Value& scalar) {
        const auto literal = settled(scalar);
        const auto held = literal ? value_of_literal(*literal) : std::nullopt;
        if (held) {
            key.push_back(*held);
        }
        return held.has_value();
    };
    if (type.is_integer() || type.is_float()) {
        return reads(value) ? std::optional(std::move(key)) : std::nullopt;
    }
    const auto* place = std::get_if<Place>(&value);
    const auto parts = place != nullptr ? parts_of(type) : std::nullopt;
    if (!parts) {
        return std::nullopt;
    }
    for (const Part& part : *parts) {
        Place scalar{place->at, part.type};
        scalar.at.path.insert(scalar.at.path.end(), part.path.begin(), part.path.end());
        if (!reads(reading_of(std::move(scalar)))) {
            return std::nullopt;
        }
    }
    return key;
}

// The keys of `type` something is supposed of in some collection, once each.
std::vector<Key> Model::keys_of(const kernel::Type& type) const {
    std::vector<Key> found;
    const auto read = [&](const Observation& at) {
        const kernel::Type* current = type_at(Observation{at.binder, {}});
        for (const std::uint64_t step : at.path) {
            const auto* table = table_of(*current);
            if (table != nullptr && table->projections[0] == type && !std::ranges::contains(found, keys_[step])) {
                found.push_back(keys_[step]);
            }
            current = &beneath(*current, step);
        }
    };
    for (const auto& [at, value] : values_) {
        read(at);
    }
    for (const auto& [at, place] : aliases_) {
        read(at);
    }
    return found;
}

// Whether `value` is the key its parts tell apart: a scalar, or an object
// chosen to be it. An object a quantifier ranges over need not be.
bool Model::is_certain(const Value& value) const {
    const auto* place = std::get_if<Place>(&value);
    return place == nullptr || place->type->is_integer() || place->type->is_float() ||
           place->at.binder < binders_.size() || witnesses_[place->at.binder - binders_.size()].exact;
}

// Whether `value` is a quantifier's whole variable where it is none of the keys
// supposed. A scalar that was given a value is read as that value instead.
bool Model::is_fresh(const Value& value) const {
    const auto* place = std::get_if<Place>(&value);
    return place != nullptr && place->at.path.empty() && place->at.binder >= binders_.size() &&
           witnesses_[place->at.binder - binders_.size()].fresh && !values_.contains(place->at);
}

// Whether the variable `binder` has a value with the parts supposed of it that
// is no key supposed of a collection.
bool Model::is_another(std::size_t binder) const {
    const kernel::Type& type = *type_at(Observation{binder, {}});
    const std::vector<Key> held = keys_of(type);
    if (held.empty()) {
        return true;
    }
    const auto parts = parts_of(type);
    if (!parts) {
        return false;
    }
    Key key;
    for (const Part& part : *parts) {
        const Observation at{binder, part.path};
        const auto known = values_.find(at);
        const auto value = known != values_.end() ? value_of_literal(known->second) : std::nullopt;
        if (value) {
            key.push_back(*value);
        } else if (!spans_.contains(at) && has_more_than(*part.type, held.size())) {
            return true;
        }
    }
    return key.size() == parts->size() && !std::ranges::contains(held, key);
}

// Supposes every part of what `at` observes to be what `key` has there. False
// where one of them is no such value.
bool Model::list(const Observation& at, const std::vector<Part>& parts, const Key& key) {
    if (parts.size() != key.size()) {
        return false;
    }
    for (std::size_t index = 0; index < parts.size(); ++index) {
        auto literal = literal_at(*parts[index].type, key[index]);
        if (!literal) {
            return false;
        }
        Observation scalar = at;
        scalar.path.insert(scalar.path.end(), parts[index].path.begin(), parts[index].path.end());
        values_.insert_or_assign(std::move(scalar), std::move(*literal));
    }
    return true;
}

void Model::unlist(const Observation& at, const std::vector<Part>& parts) {
    for (const Part& part : parts) {
        Observation scalar = at;
        scalar.path.insert(scalar.path.end(), part.path.begin(), part.path.end());
        values_.erase(scalar);
    }
}

// The innermost witness, the variable `binder`, is evaluated no more. Nothing
// outside can give it a value, so nothing outside wants one of it.
void Model::leave(std::size_t binder, const std::optional<Place>& wanted) {
    witnesses_.pop_back();
    std::erase_if(suggestions_, [&](const auto& entry) { return entry.first.binder >= binder; });
    if (wanted_ && wanted_->at.binder >= binder) {
        wanted_ = wanted;
    }
}

Truth Model::over_object(const kernel::Type& binder, const kernel::Proposition& body, Environment environment,
                         bool universal, std::size_t depth) {
    const Truth settles = universal ? Truth::False : Truth::True;
    const Truth exhausts = universal ? Truth::True : Truth::False;
    const auto* carrier = std::get_if<kernel::ValueType>(&binder.node);
    if (carrier != nullptr && carrier->identity == source::kMathFiniteSupport) {
        return Truth::Unknown;
    }
    const Observation variable{binders_.size() + witnesses_.size(), {}};
    const std::optional<Place> before = wanted_;
    const std::vector<Key> held = keys_of(binder);
    auto listable = parts_of(binder);
    const std::vector<Part> parts = listable ? std::move(*listable) : std::vector<Part>{};
    std::vector<std::optional<Value>> inner(environment.begin(), environment.end());
    inner.emplace_back(Value{Place{variable, &binder}});
    if (objects_ == 0) {
        splits_ = 0;
    }
    ++objects_;
    witnesses_.push_back(Witness{&binder, true});

    Truth answer = exhausts;
    for (const Key& key : held) {
        Truth here = Truth::Unknown;
        if (splits_ < kMaxSplits && list(variable, parts, key)) {
            ++splits_;
            here = truth(body, inner, depth + 1);
        }
        unlist(variable, parts);
        if (here != exhausts) {
            answer = here;
        }
        if (here == settles) {
            break;
        }
    }
    if (answer != settles) {
        witnesses_.back().exact = false;
        witnesses_.back().fresh = true;
        const Truth others = split(body, inner, universal, depth);
        if (others != exhausts) {
            answer = others;
        }
    }

    --objects_;
    leave(variable.binder, before);
    return answer;
}

// What `body` answers at every value the innermost witness has beside what is
// supposed of its parts: as it is, or over the range of the part it needs.
Truth Model::split(const kernel::Proposition& body, std::vector<std::optional<Value>>& inner, bool universal,
                   std::size_t depth) {
    if (splits_ >= kMaxSplits || depth > limits_.max_depth) {
        return Truth::Unknown;
    }
    ++splits_;
    const Truth settles = universal ? Truth::False : Truth::True;
    const std::size_t variable = binders_.size() + witnesses_.size() - 1;
    const std::optional<Place> before = std::exchange(wanted_, std::nullopt);
    Truth answer = truth(body, inner, depth + 1);
    if (answer == Truth::Unknown && holds_table(*witnesses_.back().type)) {
        // A value whose collections hold nothing else is one of them. It may
        // settle the quantifier, and shows nothing of the others.
        std::optional<Place> needed = std::exchange(wanted_, std::nullopt);
        witnesses_.back().closed = true;
        if (truth(body, inner, depth + 1) == settles) {
            answer = settles;
        }
        witnesses_.back().closed = false;
        if (needed) {
            wanted_ = std::move(needed);
        }
    }
    const std::optional<Place> needed = std::exchange(wanted_, before);
    if (answer == settles && !is_another(variable)) {
        return Truth::Unknown;
    }
    if (answer != Truth::Unknown || !needed || spans_.contains(needed->at)) {
        return answer;
    }
    if (needed->at.binder != variable) {
        if (!wanted_) {
            wanted_ = needed;
        }
        return Truth::Unknown;
    }
    return ranged(Ranged{needed->type, needed->at}, body, inner, universal, depth);
}

// What `body` answers where the part `at` of the innermost witness is `value`,
// one literal or every integer of a region.
Truth Model::supposing(const Observation& at, Value value, const kernel::Proposition& body,
                       std::vector<std::optional<Value>>& inner, bool universal, std::size_t depth) {
    if (const auto* region = std::get_if<Region>(&value)) {
        spans_.insert_or_assign(at, *region);
    } else if (auto* literal = std::get_if<kernel::Term>(&value)) {
        values_.insert_or_assign(at, std::move(*literal));
    }
    const Truth answer = split(body, inner, universal, depth + 1);
    values_.erase(at);
    spans_.erase(at);
    return answer;
}

} // namespace cppl::automation
