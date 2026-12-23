#include "resource_call_steps.hpp"

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/obligations/resource_contract.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

namespace {

void note_versions(const resource::ResourceState& state, std::vector<bool>& used) {
    const auto note = [&](const resource::Chunk& chunk) {
        if (chunk.version.value < used.size()) {
            used[chunk.version.value] = true;
        }
    };
    std::ranges::for_each(state.chunks, note);
    for (const resource::Guarded& guarded : state.guarded) {
        std::ranges::for_each(guarded.chunks, note);
    }
}

void note_regions(const resource::ResourceState& state, std::vector<bool>& used) {
    const auto note = [&](resource::RegionVar region) {
        if (region.value < used.size()) {
            used[region.value] = true;
        }
    };
    for (const resource::Chunk& chunk : state.chunks) {
        note(chunk.footprint.region);
    }
    for (const resource::ReleaseToken& token : state.releases) {
        note(token.region);
    }
    for (const resource::Provenance& fact : state.provenance) {
        note(fact.region);
    }
    for (const resource::RegionExtent& extent : state.extents) {
        note(extent.region);
    }
    for (const resource::Guarded& guarded : state.guarded) {
        note(guarded.provenance.region);
        for (const resource::Chunk& chunk : guarded.chunks) {
            note(chunk.footprint.region);
        }
        for (const resource::ReleaseToken& token : guarded.releases) {
            note(token.region);
        }
        for (const resource::RegionExtent& extent : guarded.extents) {
            note(extent.region);
        }
    }
}

// The first of `count` consecutive indices from `from` below `used.size()`
// that none of `used` marks.
std::expected<std::uint32_t, std::string> free_run(const std::vector<bool>& used, std::uint32_t from,
                                                   std::uint32_t count, const std::string& what) {
    for (std::uint64_t start = from; start + count <= used.size(); ++start) {
        bool free = true;
        for (std::uint64_t index = start; index < start + count && free; ++index) {
            free = !used[index];
        }
        if (free) {
            return static_cast<std::uint32_t>(start);
        }
    }
    if (count == 0) {
        return from;
    }
    return std::unexpected("the function has no " + what + " a call's instantiation may number its own from");
}

} // namespace

const resource::Summary* callee_summary(const resource::Certificate& document, const resource::Function& function,
                                        const resource::Call& call) {
    if (call.callee >= function.callees.size()) {
        return nullptr;
    }
    const resource::Callee& callee = function.callees[call.callee];
    for (const resource::FunctionCertificate& each : document.functions) {
        const resource::Summary& contract = each.program.contract;
        if (contract.symbol == callee.symbol && contract.implementation == callee.implementation) {
            return &contract;
        }
    }
    for (const resource::Summary& summary : document.imports) {
        if (summary.symbol == callee.symbol && summary.implementation == callee.implementation) {
            return &summary;
        }
    }
    return nullptr;
}

std::uint32_t summary_versions(const resource::Summary& summary) {
    std::uint32_t count = 0;
    const auto count_state = [&](const resource::ResourceState& state) {
        for (const resource::Chunk& chunk : state.chunks) {
            count = std::max(count, chunk.version.value + 1);
        }
        for (const resource::Guarded& guarded : state.guarded) {
            for (const resource::Chunk& chunk : guarded.chunks) {
                count = std::max(count, chunk.version.value + 1);
            }
        }
    };
    count_state(summary.pre);
    count_state(summary.normal.state);
    if (summary.exceptional.has_value()) {
        count_state(summary.exceptional->state);
    }
    return count;
}

std::expected<resource::Instantiation, std::string> call_instantiation(const resource::Certificate& document,
                                                                       const resource::Function& function,
                                                                       const resource::Call& call,
                                                                       const resource::ResourceState& state) {
    const resource::Summary* summary = callee_summary(document, function, call);
    if (summary == nullptr) {
        return std::unexpected("MEM-019: a call names a callee the certificate holds no summary of");
    }
    // A version or region the call numbers its own from is one no operation
    // of the function establishes and the caller does not hold.
    std::vector<bool> versions(function.versions, false);
    note_versions(state, versions);
    std::vector<bool> regions(function.regions, false);
    note_regions(state, regions);
    for (const resource::Node& node : function.nodes) {
        std::visit(
            [&](const auto& op) {
                using Op = std::decay_t<decltype(op)>;
                if constexpr (std::is_same_v<Op, resource::Acquire>) {
                    if (op.region.value < regions.size()) {
                        regions[op.region.value] = true;
                    }
                } else if constexpr (requires { op.version; }) {
                    if (op.version.value < versions.size()) {
                        versions[op.version.value] = true;
                    }
                }
            },
            node.operation);
    }
    const auto version = free_run(versions, 0, summary_versions(*summary), "versions");
    if (!version) {
        return std::unexpected(version.error());
    }
    const auto region =
        free_run(regions, function.contract.regions, summary->regions + summary->fresh_regions, "regions");
    if (!region) {
        return std::unexpected(region.error());
    }
    CallSite site;
    site.arguments = call.pointers;
    site.logical = call.logical;
    site.next_region = *region;
    site.next_version = *version;
    auto made = instantiate_call(*summary, state, site);
    if (made) {
        return std::move(*made);
    }
    if (call.pointers.empty()) {
        return std::unexpected(made.error().rule + ": " + made.error().message);
    }
    // The caller does not hold what the callee takes: each region is the
    // argument's where the caller knows it and a fresh one otherwise, so the
    // checker's rule for the call says what is missing (MEM-059).
    resource::Instantiation fallback;
    fallback.regions.reserve(summary->regions);
    for (std::uint32_t index = 0; index < summary->regions; ++index) {
        fallback.regions.push_back(resource::RegionVar{*region + index});
        fallback.generations.push_back(resource::Generation{0});
    }
    const auto bind = [&](const resource::Provenance& fact) {
        if (fact.pointer.value >= call.pointers.size() || fact.region.value >= summary->regions) {
            return;
        }
        for (const resource::Provenance& held : state.provenance) {
            if (held.pointer == call.pointers[fact.pointer.value]) {
                fallback.regions[fact.region.value] = held.region;
                fallback.generations[fact.region.value] = held.generation;
            }
        }
    };
    std::ranges::for_each(summary->pre.provenance, bind);
    for (const resource::Guarded& guarded : summary->pre.guarded) {
        bind(guarded.provenance);
    }
    for (std::uint32_t index = 0; index < summary->fresh_regions; ++index) {
        fallback.fresh.push_back(resource::RegionVar{*region + summary->regions + index});
    }
    for (std::uint32_t index = 0; index < summary_versions(*summary); ++index) {
        fallback.versions.push_back(resource::Version{*version + index});
    }
    for (std::size_t index = 0; index < summary->ghost_parameters.size(); ++index) {
        fallback.logical.push_back(resource::integer(0));
    }
    return fallback;
}

namespace {

std::optional<resource::RegionVar> designated_region(const resource::Summary& summary, std::uint32_t parameter,
                                                     bool& guarded) {
    for (const resource::Provenance& fact : summary.pre.provenance) {
        if (fact.pointer.value == parameter) {
            guarded = false;
            return fact.region;
        }
    }
    for (const resource::Guarded& each : summary.pre.guarded) {
        if (each.pointer.value == parameter) {
            guarded = true;
            return each.provenance.region;
        }
    }
    return std::nullopt;
}

const resource::Chunk* taken_of(const resource::Summary& summary, resource::RegionVar region, bool guarded) {
    if (guarded) {
        for (const resource::Guarded& each : summary.pre.guarded) {
            if (each.provenance.region == region && !each.chunks.empty()) {
                return &each.chunks.front();
            }
        }
        return nullptr;
    }
    for (const resource::Chunk& chunk : summary.pre.chunks) {
        if (chunk.footprint.region == region) {
            return &chunk;
        }
    }
    return nullptr;
}

// One step applied to `current`, or false where the rules refuse it.
bool apply(const resource::Function& function, resource::NodeState& current, const resource::GhostStep& step,
           std::vector<resource::GhostStep>& steps) {
    auto stepped = resource::derive_edge(function, current, std::span<const resource::GhostStep>(&step, 1));
    if (!stepped) {
        return false;
    }
    steps.push_back(step);
    current = std::move(stepped->state);
    return true;
}

// How many times `held` is halved to become `share`: at least once, and none
// where no number of halvings gives it.
std::optional<std::uint32_t> halvings_to(resource::Fraction held, resource::Fraction share) {
    for (std::uint32_t count = 1; count <= resource::kMaxFractionExponent; ++count) {
        const std::optional<resource::Fraction> halved = resource::half(held);
        if (!halved.has_value()) {
            return std::nullopt;
        }
        if (*halved == share) {
            return count;
        }
        held = *halved;
    }
    return std::nullopt;
}

} // namespace

std::vector<resource::GhostStep> call_preparation(const resource::Certificate& document,
                                                  const resource::Function& function, const resource::Call& call,
                                                  const resource::NodeState& state) {
    std::vector<resource::GhostStep> steps;
    const resource::Summary* summary = callee_summary(document, function, call);
    if (summary == nullptr || call.pointers.size() != summary->pointer_parameters || !call.logical.empty()) {
        return steps;
    }
    const auto instantiation = call_instantiation(document, function, call, state.resources);
    if (!instantiation) {
        return steps;
    }
    resource::NodeState current = state;
    for (std::uint32_t parameter = 0; parameter < call.pointers.size(); ++parameter) {
        bool guarded = false;
        const auto region = designated_region(*summary, parameter, guarded);
        const resource::Chunk* taken = region.has_value() ? taken_of(*summary, *region, guarded) : nullptr;
        const auto provenance =
            std::ranges::find_if(current.resources.provenance, [&](const resource::Provenance& fact) {
                return fact.pointer == call.pointers[parameter];
            });
        if (taken == nullptr || provenance == current.resources.provenance.end()) {
            continue;
        }
        const kernel::Term lo = instantiate_term(taken->footprint.lo, instantiation->logical);
        const kernel::Term hi = instantiate_term(taken->footprint.hi, instantiation->logical);
        const bool share = !taken->permission.is_whole();
        const bool forget = !share && taken->state == resource::ObjectState::Indeterminate;
        const auto& chunks = current.resources.chunks;
        const auto whole = std::ranges::find_if(chunks, [&](const resource::Chunk& chunk) {
            return chunk.footprint.region == provenance->region && chunk.permission.is_whole() &&
                   chunk.footprint.lo == lo && (share || forget || chunk.state == taken->state);
        });
        if (whole == chunks.end()) {
            continue;
        }
        auto index = static_cast<std::uint32_t>(whole - chunks.begin());
        // The caller's chunk ends where the callee's spelling of its end
        // does not: it is split there, the rest an empty range kept aside and
        // joined back after the call (MEM-018).
        if (!(whole->footprint.hi == hi)) {
            if (!apply(function, current, resource::SplitRange{index, hi}, steps)) {
                continue;
            }
            index = static_cast<std::uint32_t>(current.resources.chunks.size() - 2);
        }
        const resource::Chunk& held = current.resources.chunks[index];
        if (share && held.state == resource::ObjectState::Initialized) {
            apply(function, current, resource::SplitPermission{index}, steps);
        } else if (forget && held.state == resource::ObjectState::Initialized) {
            apply(function, current, resource::Forget{index}, steps);
        }
    }
    return steps;
}

std::vector<resource::GhostStep> call_joins(const resource::Function& function, const resource::NodeState& state,
                                            std::span<const PlannedChunk> planned) {
    std::vector<resource::GhostStep> steps;
    resource::NodeState current = state;
    const auto planned_version = [&](resource::RegionVar region, resource::Version otherwise) {
        const auto plan =
            std::ranges::find_if(planned, [&](const PlannedChunk& chunk) { return chunk.region == region; });
        return plan == planned.end() ? otherwise : plan->version;
    };
    for (bool joined = true; joined;) {
        joined = false;
        const auto& chunks = current.resources.chunks;
        for (std::uint32_t first = 0; first < chunks.size() && !joined; ++first) {
            for (std::uint32_t second = 0; second < chunks.size() && !joined; ++second) {
                const resource::Chunk left = chunks[first];
                const resource::Chunk right = chunks[second];
                if (first == second || left.footprint.region != right.footprint.region ||
                    !(left.footprint.generation == right.footprint.generation)) {
                    continue;
                }
                // Shares of one footprint, state and version.
                if (first < second && left.footprint == right.footprint && left.state == right.state &&
                    left.version == right.version && resource::sum(left.permission, right.permission)) {
                    joined = apply(function, current, resource::JoinPermission{first, second}, steps);
                    continue;
                }
                // Ranges that meet, at one permission: indeterminate where
                // either is, the contents at the planned version where they
                // differ.
                // Only where a preparation split them: an array's runs meet
                // at literal leaves, and are the plan's to lay out (MEM-057).
                if (!(left.footprint.hi == right.footprint.lo) || !(left.permission == right.permission) ||
                    resource::integer_value(left.footprint.hi).has_value()) {
                    continue;
                }
                if (left.state != right.state) {
                    const bool left_known = left.state == resource::ObjectState::Initialized;
                    const std::uint32_t known = left_known ? first : second;
                    const resource::ObjectState other = left_known ? right.state : left.state;
                    joined = other == resource::ObjectState::Indeterminate &&
                             apply(function, current, resource::Forget{known}, steps);
                    continue;
                }
                const resource::Version version =
                    left.version == right.version ? left.version : planned_version(left.footprint.region, left.version);
                joined = apply(function, current, resource::JoinRange{first, second, version}, steps);
            }
        }
    }
    return steps;
}

bool settles_at(const resource::Function& function, std::uint32_t node) {
    return function.contract.regions > 0 && node < function.nodes.size() &&
           (std::holds_alternative<resource::Return>(function.nodes[node].operation) ||
            std::holds_alternative<resource::Unwind>(function.nodes[node].operation));
}

std::vector<resource::GhostStep> exit_drops(const resource::Function& function, std::uint32_t target,
                                            std::span<const PlannedChunk> planned,
                                            const resource::ResourceState& state) {
    std::vector<resource::GhostStep> steps;
    if (!settles_at(function, target)) {
        return steps;
    }
    const auto caller = [&](resource::RegionVar region) {
        return region.value < function.contract.regions;
    };
    for (std::size_t index = state.guarded.size(); index-- > 0;) {
        if (caller(state.guarded[index].provenance.region)) {
            steps.emplace_back(resource::DropGuarded{static_cast<std::uint32_t>(index)});
        }
    }
    for (std::size_t index = state.chunks.size(); index-- > 0;) {
        const resource::RegionVar region = state.chunks[index].footprint.region;
        if (caller(region) &&
            std::ranges::none_of(planned, [&](const PlannedChunk& chunk) { return chunk.region == region; })) {
            steps.emplace_back(resource::DropChunk{static_cast<std::uint32_t>(index)});
        }
    }
    // An object the function holds at more than the share its outcome gives
    // back is halved down to that share, each other half given up: the
    // postcondition states what is held at the exit, and the rest is given up
    // (MEM-059). Only where halving reaches the share exactly; any other
    // difference stays for the checker to refuse.
    const bool returns = std::holds_alternative<resource::Return>(function.nodes[target].operation);
    if (!returns && !function.contract.exceptional.has_value()) {
        return steps;
    }
    const resource::ResourceState& outcome =
        returns ? function.contract.normal.state : function.contract.exceptional->state;
    resource::NodeState current{{}, state};
    if (!steps.empty()) {
        auto dropped = resource::derive_edge(function, current, steps);
        if (!dropped) {
            return steps;
        }
        current = std::move(dropped->state);
    }
    for (const resource::Chunk& back : outcome.chunks) {
        const auto& chunks = current.resources.chunks;
        const auto held = std::ranges::find_if(
            chunks, [&](const resource::Chunk& chunk) { return chunk.footprint.region == back.footprint.region; });
        if (held == chunks.end()) {
            continue;
        }
        auto index = static_cast<std::uint32_t>(held - chunks.begin());
        const std::optional<std::uint32_t> halvings = halvings_to(held->permission, back.permission);
        for (std::uint32_t done = 0; halvings.has_value() && done < *halvings; ++done) {
            if (!apply(function, current, resource::SplitPermission{index}, steps)) {
                break;
            }
            // The halves are the last two chunks; the last is given up.
            const auto last = static_cast<std::uint32_t>(current.resources.chunks.size() - 1);
            if (!apply(function, current, resource::DropChunk{last}, steps)) {
                break;
            }
            index = last - 1;
        }
    }
    return steps;
}

} // namespace cppl::obligations::detail
