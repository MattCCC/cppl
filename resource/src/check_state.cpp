// The resource checker's operations on states (SPEC.md MEM-015, MEM-018).

#include "check_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/state.hpp"

#include <cstddef>
#include <cstdint>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::resource::detail {
namespace {

constexpr std::string_view kValidity = "MEM-015";

bool footprint_in_scope(const Footprint& footprint, const Scope& scope) {
    return footprint.region.value < scope.regions && in_scope(footprint.lo, scope.logical) &&
           in_scope(footprint.hi, scope.logical);
}

bool chunk_in_scope(const Chunk& chunk, const Scope& scope) {
    return footprint_in_scope(chunk.footprint, scope) && is_canonical(chunk.permission) &&
           chunk.state <= ObjectState::Initialized;
}

bool release_in_scope(const ReleaseToken& token, const Scope& scope) {
    return token.region.value < scope.regions && token.form <= ReleaseForm::Unspecified &&
           (token.form == ReleaseForm::Custom) == !token.deallocator.empty();
}

bool provenance_in_scope(const Provenance& fact, const Scope& scope) {
    return fact.pointer.value < scope.pointers && fact.region.value < scope.regions && fact.stride >= 1 &&
           in_scope(fact.offset, scope.logical) && in_scope(fact.object_lo, scope.logical) &&
           in_scope(fact.object_hi, scope.logical);
}

bool extent_in_scope(const RegionExtent& extent, const Scope& scope) {
    return extent.region.value < scope.regions && extent.storage <= StorageKind::Caller &&
           in_scope(extent.leaves, scope.logical);
}

template <typename T, typename Predicate> bool all_of(const std::vector<T>& items, const Predicate& predicate) {
    for (const auto& item : items) {
        if (!predicate(item)) {
            return false;
        }
    }
    return true;
}

bool guarded_in_scope(const Guarded& guarded, const Scope& scope) {
    if (guarded.pointer.value >= scope.pointers || guarded.provenance.pointer != guarded.pointer ||
        !provenance_in_scope(guarded.provenance, scope)) {
        return false;
    }
    return all_of(guarded.chunks, [&](const Chunk& chunk) { return chunk_in_scope(chunk, scope); }) &&
           all_of(guarded.releases, [&](const ReleaseToken& token) { return release_in_scope(token, scope); }) &&
           all_of(guarded.extents, [&](const RegionExtent& extent) { return extent_in_scope(extent, scope); });
}

// A stored leaf (MEM-070): one leaf held whole and initialized; open with a
// pointer variable and owning nothing, or closed with what it owns, of a
// dynamic release form.
bool stored_in_scope(const Stored& stored, const Scope& scope) {
    const Chunk& holder = stored.holder;
    if (!chunk_in_scope(holder, scope) || !holder.permission.is_whole() || holder.state != ObjectState::Initialized ||
        stored.opened.has_value() == stored.owns.has_value() || stored.nullness > Nullness::MaybeNull) {
        return false;
    }
    if (stored.opened) {
        return stored.opened->value < scope.pointers && stored.nullness == Nullness::Null;
    }
    const Ownership& owns = *stored.owns;
    return owns.leaves >= 1 && owns.stride >= 1 && owns.leaves % owns.stride == 0 &&
           owns.state != ObjectState::Absent && owns.state <= ObjectState::Initialized &&
           owns.form > ReleaseForm::ScopeEnd && owns.form <= ReleaseForm::Custom &&
           (owns.form == ReleaseForm::Custom) == !owns.deallocator.empty();
}

std::size_t atoms(const ResourceState& state) {
    std::size_t count = state.chunks.size() + state.releases.size() + state.guarded.size() + state.provenance.size() +
                        state.extents.size() + state.null.size() + state.stored.size();
    for (const auto& guarded : state.guarded) {
        count += guarded.chunks.size() + guarded.releases.size() + guarded.extents.size();
    }
    return count;
}

bool footprint_mentions(const Footprint& footprint, std::uint32_t variable) {
    return mentions(footprint.lo, variable) || mentions(footprint.hi, variable);
}

bool provenance_mentions(const Provenance& fact, std::uint32_t variable) {
    return mentions(fact.offset, variable) || mentions(fact.object_lo, variable) || mentions(fact.object_hi, variable);
}

template <typename T, typename Predicate> bool any_of(const std::vector<T>& items, const Predicate& predicate) {
    for (const auto& item : items) {
        if (predicate(item)) {
            return true;
        }
    }
    return false;
}

void rename_footprint(Footprint& footprint, const Renaming& renaming) {
    footprint.lo = rename(footprint.lo, renaming);
    footprint.hi = rename(footprint.hi, renaming);
}

void rename_provenance(Provenance& fact, const Renaming& renaming) {
    fact.offset = rename(fact.offset, renaming);
    fact.object_lo = rename(fact.object_lo, renaming);
    fact.object_hi = rename(fact.object_hi, renaming);
}

template <typename T> bool same_multiset(const std::vector<T>& left, const std::vector<T>& right) {
    if (left.size() != right.size()) {
        return false;
    }
    std::vector<bool> used(right.size(), false);
    for (const auto& item : left) {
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

template <typename T> bool subset(const std::vector<T>& items, const std::vector<T>& of) {
    return all_of(items, [&](const T& item) { return contains(of, item); });
}

} // namespace

Checked<void> state_in_scope(const ResourceState& state, const Scope& scope, std::string_view where) {
    if (atoms(state) > kMaxAtoms) {
        return refuse("MEM-021", std::string(where) + " holds more atoms than the checker's bound");
    }
    const bool fits =
        all_of(state.chunks, [&](const Chunk& chunk) { return chunk_in_scope(chunk, scope); }) &&
        all_of(state.releases, [&](const ReleaseToken& token) { return release_in_scope(token, scope); }) &&
        all_of(state.guarded, [&](const Guarded& guarded) { return guarded_in_scope(guarded, scope); }) &&
        all_of(state.provenance, [&](const Provenance& fact) { return provenance_in_scope(fact, scope); }) &&
        all_of(state.extents, [&](const RegionExtent& extent) { return extent_in_scope(extent, scope); }) &&
        all_of(state.null, [&](const PointerVar& pointer) { return pointer.value < scope.pointers; }) &&
        all_of(state.stored, [&](const Stored& stored) { return stored_in_scope(stored, scope); });
    if (!fits) {
        return refuse(kValidity, std::string(where) +
                                     " names a variable, region or pointer the function does not have, nests past "
                                     "the checker's bound, or holds a malformed permission, form or stride");
    }
    return {};
}

Checked<void> context_in_scope(std::span<const kernel::Proposition> context, std::uint32_t logical,
                               std::string_view where) {
    if (context.size() > kMaxAtoms) {
        return refuse("MEM-021", std::string(where) + " has more context members than the checker's bound");
    }
    for (const auto& member : context) {
        if (!in_scope(member, logical)) {
            return refuse("MEM-020", std::string(where) +
                                         " has a context member over a variable the function does not have, "
                                         "or nesting past the checker's bound");
        }
    }
    return {};
}

bool state_mentions(const ResourceState& state, LogicalVar variable) {
    const std::uint32_t index = variable.value;
    const auto chunk = [&](const Chunk& item) {
        return footprint_mentions(item.footprint, index);
    };
    const auto fact = [&](const Provenance& item) {
        return provenance_mentions(item, index);
    };
    const auto extent = [&](const RegionExtent& item) {
        return mentions(item.leaves, index);
    };
    return any_of(state.chunks, chunk) || any_of(state.provenance, fact) || any_of(state.extents, extent) ||
           any_of(state.guarded,
                  [&](const Guarded& guarded) {
                      return provenance_mentions(guarded.provenance, index) || any_of(guarded.chunks, chunk) ||
                             any_of(guarded.extents, extent);
                  }) ||
           any_of(state.stored, [&](const Stored& stored) { return chunk(stored.holder); });
}

bool holds_region(const ResourceState& state, RegionVar region) {
    const auto chunk = [&](const Chunk& item) {
        return item.footprint.region == region;
    };
    const auto token = [&](const ReleaseToken& item) {
        return item.region == region;
    };
    return any_of(state.chunks, chunk) || any_of(state.releases, token) ||
           any_of(state.guarded, [&](const Guarded& guarded) {
               return guarded.provenance.region == region || any_of(guarded.chunks, chunk) ||
                      any_of(guarded.releases, token) ||
                      any_of(guarded.extents, [&](const RegionExtent& item) { return item.region == region; });
           }) ||
           any_of(state.stored, [&](const Stored& stored) { return chunk(stored.holder); });
}

bool state_mentions(const ResourceState& state, RegionVar region) {
    return holds_region(state, region) ||
           any_of(state.provenance, [&](const Provenance& item) { return item.region == region; }) ||
           any_of(state.extents, [&](const RegionExtent& item) { return item.region == region; });
}

bool holds_version(const ResourceState& state, Version version) {
    const auto chunk = [&](const Chunk& item) {
        return item.version == version;
    };
    return any_of(state.chunks, chunk) ||
           any_of(state.guarded, [&](const Guarded& guarded) { return any_of(guarded.chunks, chunk); }) ||
           any_of(state.stored, [&](const Stored& stored) { return chunk(stored.holder); });
}

void rename_state(ResourceState& state, const Renaming& renaming) {
    if (renaming.empty()) {
        return;
    }
    for (auto& chunk : state.chunks) {
        rename_footprint(chunk.footprint, renaming);
    }
    for (auto& fact : state.provenance) {
        rename_provenance(fact, renaming);
    }
    for (auto& extent : state.extents) {
        extent.leaves = rename(extent.leaves, renaming);
    }
    for (auto& guarded : state.guarded) {
        rename_provenance(guarded.provenance, renaming);
        for (auto& chunk : guarded.chunks) {
            rename_footprint(chunk.footprint, renaming);
        }
        for (auto& extent : guarded.extents) {
            extent.leaves = rename(extent.leaves, renaming);
        }
    }
    for (auto& stored : state.stored) {
        rename_footprint(stored.holder.footprint, renaming);
    }
}

std::vector<kernel::Proposition> rename_context(std::span<const kernel::Proposition> context,
                                                const Renaming& renaming) {
    std::vector<kernel::Proposition> renamed;
    renamed.reserve(context.size());
    for (const auto& member : context) {
        renamed.push_back(renaming.empty() ? member : rename(member, renaming));
    }
    return renamed;
}

const Provenance* provenance_of(const ResourceState& state, PointerVar pointer) {
    for (const auto& fact : state.provenance) {
        if (fact.pointer == pointer) {
            return &fact;
        }
    }
    return nullptr;
}

Checked<void> overwrite_pointer(ResourceState& state, PointerVar pointer) {
    if (any_of(state.guarded, [&](const Guarded& guarded) { return guarded.pointer == pointer; })) {
        return refuse("MEM-014", "pointer variable " + std::to_string(pointer.value) +
                                     " gets a new value while resources guarded by it are held; drop them first");
    }
    // A stored leaf open with it holds its value (MEM-071).
    if (any_of(state.stored, [&](const Stored& stored) { return stored.opened == pointer; })) {
        return refuse("MEM-071", "pointer variable " + std::to_string(pointer.value) +
                                     " gets a new value while a stored leaf open with it holds the old one; close "
                                     "or give it up first");
    }
    std::erase_if(state.provenance, [&](const Provenance& fact) { return fact.pointer == pointer; });
    std::erase(state.null, pointer);
    return {};
}

bool same_linear(const ResourceState& left, const ResourceState& right) {
    return same_multiset(left.chunks, right.chunks) && same_multiset(left.releases, right.releases) &&
           same_multiset(left.guarded, right.guarded) && same_multiset(left.stored, right.stored);
}

bool facts_within(const ResourceState& facts, const ResourceState& state) {
    return subset(facts.provenance, state.provenance) && subset(facts.extents, state.extents) &&
           subset(facts.null, state.null);
}

void append(ResourceState& state, const ResourceState& added) {
    state.chunks.insert(state.chunks.end(), added.chunks.begin(), added.chunks.end());
    state.releases.insert(state.releases.end(), added.releases.begin(), added.releases.end());
    state.guarded.insert(state.guarded.end(), added.guarded.begin(), added.guarded.end());
    state.provenance.insert(state.provenance.end(), added.provenance.begin(), added.provenance.end());
    state.extents.insert(state.extents.end(), added.extents.begin(), added.extents.end());
    state.null.insert(state.null.end(), added.null.begin(), added.null.end());
    state.stored.insert(state.stored.end(), added.stored.begin(), added.stored.end());
}

} // namespace cppl::resource::detail
