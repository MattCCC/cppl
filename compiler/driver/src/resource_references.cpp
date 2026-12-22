#include "resource_references.hpp"

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <vector>

namespace cppl::driver::detail {
namespace {

using clangbridge::ImplicitSummary;

const kernel::Type kZ{kernel::kMathInteger};

kernel::Term variable(std::size_t index) {
    return kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(index)});
}

// The stride the provenance of pointer parameter `pointer` states: the
// leaves of the object it designates.
std::optional<std::uint32_t> stride_of(const resource::Summary& summary, std::uint32_t pointer) {
    for (const resource::Provenance& fact : summary.pre.provenance) {
        if (fact.pointer == resource::PointerVar{pointer}) {
            return fact.stride;
        }
    }
    return std::nullopt;
}

// One element of all the leaves of an object at offset 0 of `region`, as
// the object `this` designates is (MEM-065).
resource::Provenance whole_object(std::uint32_t pointer, std::uint32_t leaves) {
    return resource::Provenance{resource::PointerVar{pointer},
                                resource::RegionVar{pointer},
                                resource::Generation{0},
                                resource::integer(0),
                                resource::integer(0),
                                resource::integer(leaves),
                                leaves};
}

// What a pointer parameter's summary takes: a class object's leaves, or the
// one element at a scalar's offset.
resource::Footprint footprint_of(const resource::Provenance& designated) {
    return resource::Footprint{designated.region, resource::Generation{0}, designated.offset,
                               designated.stride == 1 && !resource::integer_value(designated.offset).has_value()
                                   ? resource::plus(designated.offset, resource::integer(1))
                                   : resource::integer(designated.stride)};
}

} // namespace

std::expected<void, std::string> reference_summary_form(const clangbridge::ResourceProgram& lowered) {
    const resource::Summary& summary = lowered.program.contract;
    const std::unexpected<std::string> unlike("the resource program does not state the summary its rule derives of "
                                              "the objects its reference parameters designate (SPEC.md MEM-069)");
    const ImplicitSummary kind = lowered.implicit;
    if (lowered.references.empty() ||
        (kind != ImplicitSummary::None && kind != ImplicitSummary::Member && kind != ImplicitSummary::ConstMember)) {
        return unlike;
    }
    const std::uint32_t base = kind == ImplicitSummary::None ? 0 : 1;
    const auto pointers = static_cast<std::uint32_t>(base + lowered.references.size());
    if (summary.origin != resource::SummaryOrigin::Checked || summary.pointer_parameters != pointers ||
        summary.regions != pointers || summary.pointer_results != 0 || summary.fresh_regions != 0 ||
        !summary.logical_parameters.empty() || !summary.live.empty() || summary.exceptional.has_value() ||
        !summary.normal.facts.empty() || summary.logical_results.size() > 1 ||
        summary.pre.provenance.size() != pointers) {
        return unlike;
    }
    const auto whole = resource::Fraction::whole();
    const resource::Fraction share{1, 1};
    resource::ResourceState pre;
    resource::ResourceState normal;
    std::vector<kernel::Type> ghosts;
    std::vector<kernel::Proposition> preconditions;
    std::uint32_t version = 0;
    // The object `this` designates, as MEM-065 states it: version 0 taken,
    // version 1 given back by a function that is not `const`.
    if (base == 1) {
        const auto leaves = stride_of(summary, 0);
        if (!leaves.has_value() || *leaves == 0) {
            return unlike;
        }
        const bool constant = kind == ImplicitSummary::ConstMember;
        const resource::Provenance designated = whole_object(0, *leaves);
        pre.provenance.push_back(designated);
        pre.chunks.push_back(resource::Chunk{footprint_of(designated), constant ? share : whole,
                                             resource::ObjectState::Initialized, resource::Version{version++}});
        normal.chunks.push_back(pre.chunks.back());
        if (!constant) {
            normal.chunks.back().version = resource::Version{version++};
        }
    }
    // Each reference parameter: its taken version in parameter order, then
    // each `T&`'s given-back version in parameter order.
    std::vector<resource::Chunk> taken;
    for (std::size_t index = 0; index < lowered.references.size(); ++index) {
        const clangbridge::ImplicitReference& reference = lowered.references[index];
        const auto pointer = static_cast<std::uint32_t>(base + index);
        resource::Provenance designated;
        if (reference.object) {
            const auto leaves = stride_of(summary, pointer);
            if (!leaves.has_value() || *leaves == 0) {
                return unlike;
            }
            designated = whole_object(pointer, *leaves);
        } else {
            const std::size_t ghost = ghosts.size();
            ghosts.insert(ghosts.end(), {kZ, kZ, kZ});
            designated = resource::Provenance{resource::PointerVar{pointer},
                                              resource::RegionVar{pointer},
                                              resource::Generation{0},
                                              variable(ghost),
                                              variable(ghost + 1),
                                              variable(ghost + 2),
                                              1};
            preconditions.push_back(resource::at_most(designated.object_lo, designated.offset));
            preconditions.push_back(
                resource::at_most(resource::plus(designated.offset, resource::integer(1)), designated.object_hi));
        }
        pre.provenance.push_back(designated);
        taken.push_back(resource::Chunk{footprint_of(designated), reference.shared ? share : whole,
                                        resource::ObjectState::Initialized, resource::Version{version++}});
        pre.chunks.push_back(taken.back());
    }
    for (std::size_t index = 0; index < lowered.references.size(); ++index) {
        resource::Chunk back = taken[index];
        if (!lowered.references[index].shared) {
            back.version = resource::Version{version++};
        }
        normal.chunks.push_back(back);
    }
    if (!(summary.pre == pre) || !(summary.normal.state == normal) || summary.ghost_parameters != ghosts ||
        summary.preconditions != preconditions) {
        return unlike;
    }
    return {};
}

} // namespace cppl::driver::detail
