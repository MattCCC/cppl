#include "cppl/resource/state.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

namespace cppl::resource {

namespace {

constexpr std::uint64_t power_of_two(std::uint8_t exponent) noexcept {
    return std::uint64_t{1} << exponent;
}

// Two lists hold the same elements as multisets. Quadratic, over lists the
// checker bounds (kMaxAtoms), and with no order on the elements to get wrong.
template <typename T> bool same_multiset(const std::vector<T>& left, const std::vector<T>& right) {
    if (left.size() != right.size()) {
        return false;
    }
    std::vector<bool> used(right.size(), false);
    for (const T& item : left) {
        bool found = false;
        for (std::size_t index = 0; index < right.size(); ++index) {
            if (!used[index] && right[index] == item) {
                used[index] = true;
                found = true;
                break;
            }
        }
        if (!found) {
            return false;
        }
    }
    return true;
}

} // namespace

bool is_canonical(Fraction fraction) noexcept {
    if (fraction.exponent > kMaxFractionExponent || fraction.numerator == 0) {
        return false;
    }
    if (fraction.numerator > power_of_two(fraction.exponent)) {
        return false;
    }
    return fraction.exponent == 0 || (fraction.numerator & 1U) == 1U;
}

std::optional<Fraction> half(Fraction fraction) noexcept {
    if (!is_canonical(fraction) || fraction.exponent == kMaxFractionExponent) {
        return std::nullopt;
    }
    // An odd numerator stays odd over twice the denominator; the whole, 1/1,
    // becomes 1/2.
    return Fraction{fraction.numerator, static_cast<std::uint8_t>(fraction.exponent + 1U)};
}

std::optional<Fraction> sum(Fraction left, Fraction right) noexcept {
    if (!is_canonical(left) || !is_canonical(right)) {
        return std::nullopt;
    }
    const std::uint8_t exponent = left.exponent > right.exponent ? left.exponent : right.exponent;
    // Each numerator is at most 2^62 after scaling, so the sum is at most
    // 2^63 and cannot wrap.
    std::uint64_t numerator = (left.numerator << static_cast<std::uint8_t>(exponent - left.exponent)) +
                              (right.numerator << static_cast<std::uint8_t>(exponent - right.exponent));
    if (numerator > power_of_two(exponent)) {
        return std::nullopt;
    }
    std::uint8_t reduced = exponent;
    while (reduced > 0 && (numerator & 1U) == 0U) {
        numerator >>= 1U;
        --reduced;
    }
    return Fraction{numerator, reduced};
}

bool same_atoms(const ResourceState& left, const ResourceState& right) {
    return same_multiset(left.chunks, right.chunks) && same_multiset(left.releases, right.releases) &&
           same_multiset(left.guarded, right.guarded) && same_multiset(left.provenance, right.provenance) &&
           same_multiset(left.extents, right.extents) && same_multiset(left.null, right.null) &&
           same_multiset(left.stored, right.stored);
}

std::string describe(ObjectState state) {
    switch (state) {
        case ObjectState::Absent:
            return "absent";
        case ObjectState::Indeterminate:
            return "indeterminate";
        case ObjectState::Initialized:
            return "initialized";
    }
    return "unknown object state";
}

std::string describe(StorageKind storage) {
    switch (storage) {
        case StorageKind::Automatic:
            return "automatic";
        case StorageKind::Temporary:
            return "temporary";
        case StorageKind::Static:
            return "static";
        case StorageKind::ThreadLocal:
            return "thread-local";
        case StorageKind::Dynamic:
            return "dynamic";
        case StorageKind::Caller:
            return "caller";
    }
    return "unknown storage";
}

std::string describe(ReleaseForm form) {
    switch (form) {
        case ReleaseForm::ScopeEnd:
            return "scope end";
        case ReleaseForm::DeleteScalar:
            return "delete";
        case ReleaseForm::DeleteArray:
            return "delete[]";
        case ReleaseForm::OperatorDelete:
            return "operator delete";
        case ReleaseForm::Free:
            return "free";
        case ReleaseForm::Custom:
            return "custom deallocation";
        case ReleaseForm::Unspecified:
            return "unspecified release form";
    }
    return "unknown release form";
}

std::string describe(Fraction fraction) {
    if (fraction.is_whole()) {
        return "1";
    }
    return std::to_string(fraction.numerator) + "/2^" + std::to_string(fraction.exponent);
}

std::string describe(Nullness nullness) {
    switch (nullness) {
        case Nullness::NotNull:
            return "not null";
        case Nullness::Null:
            return "null";
        case Nullness::MaybeNull:
            return "maybe null";
    }
    return "unknown nullness";
}

} // namespace cppl::resource
