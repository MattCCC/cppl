#include "resource_call_steps.hpp"

#include "cppl/obligations/resource_contract.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <cstdint>
#include <expected>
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
    if (!made) {
        return std::unexpected(made.error().rule + ": " + made.error().message);
    }
    return std::move(*made);
}

} // namespace cppl::obligations::detail
