#pragma once

#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/state.hpp"

#include <expected>
#include <span>
#include <string>
#include <vector>

// The runs the lowering planned for an array (SPEC.md MEM-057), as they are
// laid out where every bound is a literal (resource_layout.cpp) and where one
// is a term (resource_ranges.cpp).
namespace cppl::obligations::detail {

struct PlannedRun {
    PlannedLeaves leaves;
    resource::ObjectState state = resource::ObjectState::Absent;
    resource::Version version;
};

// The runs `plan` gives `region`, in its order.
[[nodiscard]] inline std::expected<std::vector<PlannedRun>, std::string> planned_runs(
    std::span<const PlannedChunk> plan, resource::RegionVar region) {
    std::vector<PlannedRun> runs;
    for (const PlannedChunk& planned : plan) {
        if (planned.region != region) {
            continue;
        }
        if (!planned.leaves) {
            return std::unexpected("an array is planned both as runs and as one chunk");
        }
        runs.push_back({*planned.leaves, planned.state, planned.version});
    }
    return runs;
}

} // namespace cppl::obligations::detail
