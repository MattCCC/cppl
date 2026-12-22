// What a rejected access says of its cause (RFC 0031 MSP-003): the `End` or
// `Release` that ended what the access needed. Diagnostics alone: nothing
// here is read by a rule, and no verdict depends on it.

#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <type_traits>
#include <variant>
#include <vector>

namespace cppl::resource {
namespace {

// The pointer an access goes through, for the operations that take a chunk
// at a pointer's region.
std::optional<PointerVar> accessed(const Operation& operation) {
    return std::visit(
        [](const auto& access) -> std::optional<PointerVar> {
            using Access = std::decay_t<decltype(access)>;
            if constexpr (std::is_same_v<Access, Read> || std::is_same_v<Access, ReadPointer> ||
                          std::is_same_v<Access, Write> || std::is_same_v<Access, End> ||
                          std::is_same_v<Access, Release> || std::is_same_v<Access, Offset> ||
                          std::is_same_v<Access, Member> || std::is_same_v<Access, Launder>) {
                return access.pointer;
            } else {
                return std::nullopt;
            }
        },
        operation);
}

// The chunk a node proof says its rule takes, if it names one it holds.
const Chunk* taken(const NodeProof& proof) {
    if (!proof.chunk || *proof.chunk >= proof.input.resources.chunks.size()) {
        return nullptr;
    }
    return &proof.input.resources.chunks[*proof.chunk];
}

// Whether each node can reach `node` by one edge or more.
std::vector<bool> reaching(const Function& function, std::uint32_t node) {
    const std::size_t count = function.nodes.size();
    std::vector<std::vector<std::uint32_t>> predecessors(count);
    for (std::uint32_t from = 0; from < count; ++from) {
        for (const Edge& edge : function.nodes[from].edges) {
            if (edge.target < count) {
                predecessors[edge.target].push_back(from);
            }
        }
    }
    std::vector<bool> reaches(count, false);
    std::vector<std::uint32_t> work = predecessors[node];
    while (!work.empty()) {
        const std::uint32_t at = work.back();
        work.pop_back();
        if (reaches[at]) {
            continue;
        }
        reaches[at] = true;
        work.insert(work.end(), predecessors[at].begin(), predecessors[at].end());
    }
    return reaches;
}

} // namespace

std::optional<Lapse> lapse(const Function& function, std::span<const NodeProof> proofs, std::uint32_t node,
                           const NodeState& input) {
    if (node >= function.nodes.size()) {
        return std::nullopt;
    }
    const Operation& operation = function.nodes[node].operation;
    const std::optional<PointerVar> pointer = accessed(operation);
    if (!pointer) {
        return std::nullopt;
    }
    const ResourceState& held = input.resources;
    const auto fact = std::find_if(held.provenance.begin(), held.provenance.end(),
                                   [&](const Provenance& known) { return known.pointer == *pointer; });
    if (fact == held.provenance.end()) {
        return std::nullopt;
    }
    const auto of_region = [&](const Chunk& chunk) {
        return chunk.footprint.region == fact->region;
    };
    const bool storage = std::any_of(held.chunks.begin(), held.chunks.end(), of_region) ||
                         std::any_of(held.releases.begin(), held.releases.end(),
                                     [&](const ReleaseToken& token) { return token.region == fact->region; });
    const bool live = std::any_of(held.chunks.begin(), held.chunks.end(), [&](const Chunk& chunk) {
        return of_region(chunk) && chunk.footprint.generation == fact->generation && chunk.state != ObjectState::Absent;
    });
    const bool later = std::any_of(held.chunks.begin(), held.chunks.end(), [&](const Chunk& chunk) {
        return of_region(chunk) && chunk.footprint.generation > fact->generation;
    });
    Lapse::Event event = Lapse::Event::End;
    if (std::holds_alternative<Release>(operation) || !storage) {
        // Released already: nothing of the region is held.
        if (storage) {
            return std::nullopt;
        }
        event = Lapse::Event::Release;
    } else if (live || !later) {
        return std::nullopt;
    }
    const std::vector<bool> reaches = reaching(function, node);
    std::optional<Lapse> found;
    for (std::uint32_t by = 0; by < function.nodes.size() && by < proofs.size(); ++by) {
        const Chunk* chunk = taken(proofs[by]);
        if (!reaches[by] || chunk == nullptr || !of_region(*chunk)) {
            continue;
        }
        const Operation& cause = function.nodes[by].operation;
        const bool ended = event == Lapse::Event::End && std::holds_alternative<End>(cause) &&
                           chunk->footprint.generation == fact->generation;
        const bool released = event == Lapse::Event::Release && std::holds_alternative<Release>(cause);
        if (!ended && !released) {
            continue;
        }
        if (found) {
            // Two could have: which one did is not determined here.
            return std::nullopt;
        }
        found = Lapse{0, node, event, by};
    }
    return found;
}

} // namespace cppl::resource
