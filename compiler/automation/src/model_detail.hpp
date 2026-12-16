#pragma once

#include "cppl/kernel/types.hpp"
#include "cppl/source/math_domain.hpp"
#include "model.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <variant>

// How a value is observed, as the evaluation of a goal reads it (model.cpp,
// model_objects.cpp).
namespace cppl::automation::model_detail {

// Instances of a nested quantifier evaluated, and elements of two arrays
// compared, at most. A range of no more than these is evaluated whole.
inline constexpr std::size_t kMaxInstances = 64;

// The signature of a table a mathematical collection is observed through: its
// key and its result.
[[nodiscard]] inline const kernel::ValueType* table_of(const kernel::Type& type) {
    const auto* table = std::get_if<kernel::ValueType>(&type.node);
    return table != nullptr && table->identity == source::kMathLookup && table->projections.size() == 2 ? table
                                                                                                        : nullptr;
}

[[nodiscard]] inline bool holds_table(const kernel::Type& type, unsigned depth = 0) {
    if (table_of(type) != nullptr) {
        return true;
    }
    if (depth > 32) {
        return false;
    }
    if (const auto* record = std::get_if<kernel::ValueType>(&type.node)) {
        return std::ranges::any_of(record->projections,
                                   [&](const kernel::Type& part) { return holds_table(part, depth + 1); });
    }
    const auto* domain = std::get_if<kernel::IndexedType>(&type.node);
    return domain != nullptr && domain->element.size() == 1 && holds_table(domain->element.front(), depth + 1);
}

// The type of what one step of a path observes of a value of `type`.
[[nodiscard]] inline const kernel::Type& beneath(const kernel::Type& type, std::uint64_t step) {
    if (const auto* table = table_of(type)) {
        return table->projections[1];
    }
    const auto* record = std::get_if<kernel::ValueType>(&type.node);
    return record != nullptr ? record->projections[step] : std::get<kernel::IndexedType>(type.node).element.front();
}

// The signature of a value whose every projection is an observation of it. A
// lookup of a mathematical collection is observed at its keys instead.
[[nodiscard]] inline const kernel::ValueType* record_of(const kernel::Type& type) {
    const auto* record = std::get_if<kernel::ValueType>(&type.node);
    return record != nullptr && record->identity != source::kMathLookup ? record : nullptr;
}

[[nodiscard]] inline bool begins(const Observation& at, const Observation& with) {
    return at.binder == with.binder && at.path.size() >= with.path.size() &&
           std::equal(with.path.begin(), with.path.end(), at.path.begin());
}

[[nodiscard]] inline Place part(const Place& whole, std::uint64_t step, const kernel::Type& type) {
    Place place{whole.at, &type};
    place.at.path.push_back(step);
    return place;
}

} // namespace cppl::automation::model_detail
