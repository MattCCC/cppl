#pragma once

#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <array>
#include <cstddef>
#include <optional>
#include <string_view>
#include <utility>
#include <variant>

namespace cppl::artifact::detail {

// The one spelling of each enumerator a certificate writes, for the writer
// and the reader alike. Each table holds every enumerator, in order, so the
// writer finds a name by position and the reader the enumerator by name.

inline constexpr std::array<std::string_view, 3> kObjectStateNames = {"absent", "indeterminate", "initialized"};
inline constexpr std::array<std::string_view, 6> kStorageNames = {"automatic",    "temporary", "static",
                                                                  "thread-local", "dynamic",   "caller"};
inline constexpr std::array<std::string_view, 7> kReleaseFormNames = {
    "scope-end", "delete-scalar", "delete-array", "operator-delete", "free", "custom", "unspecified"};
inline constexpr std::array<std::string_view, 6> kEdgeKindNames = {"normal", "exceptional", "true",
                                                                   "false",  "not-null",    "null"};
inline constexpr std::array<std::string_view, 3> kSummaryOriginNames = {"checked", "imported", "asserted"};
inline constexpr std::array<std::string_view, 3> kNullnessNames = {"not-null", "null", "maybe-null"};

static_assert(std::to_underlying(resource::ObjectState::Initialized) + 1 == kObjectStateNames.size());
static_assert(std::to_underlying(resource::StorageKind::Caller) + 1 == kStorageNames.size());
static_assert(std::to_underlying(resource::ReleaseForm::Unspecified) + 1 == kReleaseFormNames.size());
static_assert(std::to_underlying(resource::EdgeKind::Null) + 1 == kEdgeKindNames.size());
static_assert(std::to_underlying(resource::SummaryOrigin::Asserted) + 1 == kSummaryOriginNames.size());
static_assert(std::to_underlying(resource::Nullness::MaybeNull) + 1 == kNullnessNames.size());

// The tag of each operation and ghost step, in the order of its variant.
inline constexpr std::array<std::string_view, 23> kOperationTags = {
    "assign", "branch",  "test-null", "acquire",   "begin",   "read",  "read-pointer", "write",
    "end",    "release", "launder",   "offset",    "member",  "copy",  "null",         "call",
    "assume", "return",  "unwind",    "terminate", "require", "store", "read-stored"};
inline constexpr std::array<std::string_view, 12> kStepTags = {
    "split-range", "join-range",   "split-permission", "join-permission", "forget", "drop-chunk",
    "drop-token",  "drop-guarded", "revise",           "close",           "weaken", "unhold"};

static_assert(std::variant_size_v<resource::Operation> == kOperationTags.size());
static_assert(std::variant_size_v<resource::GhostStep> == kStepTags.size());

template <typename Enum, std::size_t Size>
[[nodiscard]] constexpr std::string_view name_of(const std::array<std::string_view, Size>& names, Enum value) {
    return names[static_cast<std::size_t>(std::to_underlying(value))];
}

template <typename Enum, std::size_t Size>
[[nodiscard]] constexpr std::optional<Enum> named(const std::array<std::string_view, Size>& names,
                                                  std::string_view name) {
    for (std::size_t index = 0; index < Size; ++index) {
        if (names[index] == name) {
            return static_cast<Enum>(index);
        }
    }
    return std::nullopt;
}

} // namespace cppl::artifact::detail
