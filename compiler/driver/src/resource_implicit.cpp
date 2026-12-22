#include "resource_implicit.hpp"

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "resource_references.hpp"

#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {
namespace {

using clangbridge::ImplicitSummary;

// The chunk of leaves [lo, hi) of region 0, the object `this` designates.
resource::Chunk object_chunk(std::uint32_t lo, std::uint32_t hi, resource::Generation generation,
                             resource::Fraction permission, resource::ObjectState state, resource::Version version) {
    return resource::Chunk{
        resource::Footprint{resource::RegionVar{0}, generation, resource::integer(lo), resource::integer(hi)},
        permission, state, version};
}

std::optional<std::uint32_t> literal(const kernel::Term& term) {
    const auto value = resource::integer_value(term);
    if (!value.has_value() || *value < 0 || *value > UINT32_MAX) {
        return std::nullopt;
    }
    return static_cast<std::uint32_t>(*value);
}

// A constructor's normal outcome: the object's leaves, each held whole by one
// chunk of a run in leaf order, alive, each run at a version of its own after
// the one the constructor takes (MEM-067).
bool constructed(const std::vector<resource::Chunk>& chunks, std::uint32_t leaves) {
    std::uint32_t next = 0;
    std::vector<std::uint32_t> versions;
    for (const resource::Chunk& chunk : chunks) {
        const auto lo = literal(chunk.footprint.lo);
        const auto hi = literal(chunk.footprint.hi);
        if (!lo || !hi || *lo != next || *hi <= *lo || !(chunk.footprint.region == resource::RegionVar{0}) ||
            !(chunk.footprint.generation == resource::Generation{0}) || !chunk.permission.is_whole() ||
            chunk.state == resource::ObjectState::Absent || chunk.version.value == 0) {
            return false;
        }
        for (const std::uint32_t seen : versions) {
            if (seen == chunk.version.value) {
                return false;
            }
        }
        versions.push_back(chunk.version.value);
        next = *hi;
    }
    return next == leaves && !chunks.empty();
}

} // namespace

std::expected<void, std::string> implicit_summary_form(const clangbridge::ResourceProgram& lowered) {
    // With reference parameters, `this`'s form and theirs (MEM-069).
    if (!lowered.references.empty()) {
        return reference_summary_form(lowered);
    }
    const ImplicitSummary kind = lowered.implicit;
    const resource::Summary& summary = lowered.program.contract;
    const std::unexpected<std::string> unlike(
        "the resource program does not state the summary its rule derives of the object 'this' designates "
        "(SPEC.md " +
        std::string(kind == ImplicitSummary::Constructor || kind == ImplicitSummary::Destructor ? "MEM-067"
                                                                                                : "MEM-065") +
        ")");
    if (kind == ImplicitSummary::None || summary.origin != resource::SummaryOrigin::Checked ||
        summary.pointer_parameters != 1 || summary.regions != 1 || summary.pointer_results != 0 ||
        summary.fresh_regions != 0 || !summary.logical_parameters.empty() || !summary.ghost_parameters.empty() ||
        !summary.preconditions.empty() || !summary.live.empty() || summary.exceptional.has_value() ||
        !summary.normal.facts.empty()) {
        return unlike;
    }
    const bool member = kind == ImplicitSummary::Member || kind == ImplicitSummary::ConstMember;
    if (summary.logical_results.size() > (member ? 1U : 0U) || summary.pre.provenance.size() != 1) {
        return unlike;
    }
    const resource::Provenance& designated = summary.pre.provenance.front();
    const std::uint32_t leaves = designated.stride;
    if (leaves == 0 || !(designated.pointer == resource::PointerVar{0}) ||
        !(designated.region == resource::RegionVar{0}) || !(designated.generation == resource::Generation{0}) ||
        literal(designated.offset) != 0U || literal(designated.object_lo) != 0U ||
        literal(designated.object_hi) != leaves) {
        return unlike;
    }
    // The pre-state is the object's chunk and its provenance alone; the
    // normal outcome's is a chunk of it alone.
    resource::ResourceState pre;
    pre.provenance = summary.pre.provenance;
    resource::ResourceState normal;
    const auto whole = resource::Fraction::whole();
    switch (kind) {
        case ImplicitSummary::Constructor:
            pre.chunks = {object_chunk(0, leaves, resource::Generation{0}, whole, resource::ObjectState::Absent,
                                       resource::Version{0})};
            if (!constructed(summary.normal.state.chunks, leaves)) {
                return unlike;
            }
            normal.chunks = summary.normal.state.chunks;
            break;
        case ImplicitSummary::Destructor:
            pre.chunks = {object_chunk(0, leaves, resource::Generation{0}, whole, resource::ObjectState::Initialized,
                                       resource::Version{0})};
            normal.chunks = {object_chunk(0, leaves, resource::Generation{1}, whole, resource::ObjectState::Absent,
                                          resource::Version{1})};
            break;
        case ImplicitSummary::Member:
            pre.chunks = {object_chunk(0, leaves, resource::Generation{0}, whole, resource::ObjectState::Initialized,
                                       resource::Version{0})};
            normal.chunks = {object_chunk(0, leaves, resource::Generation{0}, whole, resource::ObjectState::Initialized,
                                          resource::Version{1})};
            break;
        case ImplicitSummary::ConstMember:
            // A share, which no write can be made through, given back as it
            // was taken.
            pre.chunks = {object_chunk(0, leaves, resource::Generation{0}, resource::Fraction{1, 1},
                                       resource::ObjectState::Initialized, resource::Version{0})};
            normal.chunks = pre.chunks;
            break;
        case ImplicitSummary::None:
            return unlike;
    }
    if (!(summary.pre == pre) || !(summary.normal.state == normal)) {
        return unlike;
    }
    return {};
}

bool implicit_entry_contract(const clangbridge::ResourceProgram& lowered) {
    return lowered.implicit == ImplicitSummary::Destructor || lowered.implicit == ImplicitSummary::Member ||
           lowered.implicit == ImplicitSummary::ConstMember ||
           !lowered.references.empty(); // a referent initialized, more than C++ gives (MEM-069)
}

} // namespace cppl::driver::detail
