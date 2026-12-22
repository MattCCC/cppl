// The ghost steps that bring an array's chunks to the runs the lowering
// planned for a node (SPEC.md MEM-018, MEM-057). The steps are only proposed
// here: the checker replays each of them by its own rule, and owes every bound
// a split moves.

#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace cppl::obligations {
namespace {

// A planned run's bound, or a held chunk's bound where it is a literal.
std::optional<std::int64_t> bound(const kernel::Term& term) {
    const auto value = resource::integer_value(term);
    if (!value || *value < 0 || *value > kernel::Wide{std::numeric_limits<std::uint32_t>::max()}) {
        return std::nullopt;
    }
    return static_cast<std::int64_t>(*value);
}

// The chunks a state holds, changed as the checker changes them: a step
// consumes atoms where they stand and appends what it produces.
class Layout {
  public:
    explicit Layout(std::vector<resource::Chunk> chunks) : chunks_(std::move(chunks)) {}

    std::expected<void, std::string> region(resource::RegionVar region, std::vector<PlannedChunk> runs) {
        std::ranges::sort(runs, {}, [](const PlannedChunk& run) { return run.leaves->lo; });
        for (std::size_t index = 1; index < runs.size(); ++index) {
            if (runs[index - 1].leaves->hi != runs[index].leaves->lo) {
                return std::unexpected("the runs planned for an array do not follow one another");
            }
        }
        for (const PlannedChunk& run : runs) {
            if (run.leaves->lo >= run.leaves->hi) {
                return std::unexpected("a run planned for an array covers no leaf");
            }
            for (const std::uint32_t cut : {run.leaves->lo, run.leaves->hi}) {
                if (auto split = split_at(region, cut); !split) {
                    return split;
                }
            }
        }
        for (const PlannedChunk& run : runs) {
            if (auto shaped = shape(region, run); !shaped) {
                return shaped;
            }
        }
        return {};
    }

    std::vector<resource::GhostStep> steps() && {
        return std::move(steps_);
    }

  private:
    std::vector<resource::Chunk> chunks_;
    std::vector<resource::GhostStep> steps_;

    void replace(std::size_t index, resource::Chunk chunk) {
        chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(index));
        chunks_.push_back(std::move(chunk));
    }

    // The chunk of `region` with literal bounds that holds `cut` strictly
    // inside is split there.
    std::expected<void, std::string> split_at(resource::RegionVar region, std::uint32_t cut) {
        for (std::size_t index = 0; index < chunks_.size(); ++index) {
            const resource::Chunk& chunk = chunks_[index];
            if (chunk.footprint.region != region) {
                continue;
            }
            const auto lo = bound(chunk.footprint.lo);
            const auto hi = bound(chunk.footprint.hi);
            if (!lo || !hi) {
                return std::unexpected("a chunk of an array has a bound that is not a literal");
            }
            if (*lo < cut && cut < *hi) {
                resource::Chunk low = chunk;
                resource::Chunk high = chunk;
                low.footprint.hi = resource::integer(cut);
                high.footprint.lo = resource::integer(cut);
                steps_.emplace_back(resource::SplitRange{static_cast<std::uint32_t>(index), resource::integer(cut)});
                chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(index));
                chunks_.push_back(std::move(low));
                chunks_.push_back(std::move(high));
                return {};
            }
        }
        return {};
    }

    // The chunks inside one planned run take its state and version, then are
    // joined, the lowest first.
    std::expected<void, std::string> shape(resource::RegionVar region, const PlannedChunk& run) {
        const auto inside = [&](const resource::Chunk& chunk) {
            const auto lo = bound(chunk.footprint.lo);
            return chunk.footprint.region == region && lo && *lo >= run.leaves->lo && *lo < run.leaves->hi;
        };
        for (bool changed = true; changed;) {
            changed = false;
            for (std::size_t index = 0; index < chunks_.size() && !changed; ++index) {
                resource::Chunk chunk = chunks_[index];
                if (!inside(chunk)) {
                    continue;
                }
                const auto position = static_cast<std::uint32_t>(index);
                if (chunk.state == resource::ObjectState::Initialized &&
                    run.state == resource::ObjectState::Indeterminate) {
                    chunk.state = resource::ObjectState::Indeterminate;
                    steps_.emplace_back(resource::Forget{position});
                    replace(index, std::move(chunk));
                    changed = true;
                } else if (chunk.state != run.state) {
                    return std::unexpected("a chunk of an array cannot be brought to the state planned for it");
                } else if (chunk.version != run.version) {
                    chunk.version = run.version;
                    steps_.emplace_back(resource::Revise{position, run.version});
                    replace(index, std::move(chunk));
                    changed = true;
                }
            }
        }
        for (bool joined = true; joined;) {
            joined = false;
            for (std::size_t low = 0; low < chunks_.size() && !joined; ++low) {
                if (!inside(chunks_[low])) {
                    continue;
                }
                for (std::size_t high = 0; high < chunks_.size() && !joined; ++high) {
                    if (high == low || !inside(chunks_[high]) ||
                        !(chunks_[low].footprint.hi == chunks_[high].footprint.lo)) {
                        continue;
                    }
                    resource::Chunk whole = chunks_[low];
                    whole.footprint.hi = chunks_[high].footprint.hi;
                    steps_.emplace_back(resource::JoinRange{static_cast<std::uint32_t>(low),
                                                            static_cast<std::uint32_t>(high), run.version});
                    chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(std::max(low, high)));
                    chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(std::min(low, high)));
                    chunks_.push_back(std::move(whole));
                    joined = true;
                }
            }
        }
        return {};
    }
};

} // namespace

std::expected<std::vector<resource::GhostStep>, std::string> layout_steps(const resource::ResourceState& from,
                                                                          std::span<const PlannedChunk> plan) {
    std::vector<resource::RegionVar> regions;
    for (const PlannedChunk& planned : plan) {
        if (planned.leaves && std::ranges::find(regions, planned.region) == regions.end()) {
            regions.push_back(planned.region);
        }
    }
    Layout layout(from.chunks);
    for (const resource::RegionVar region : regions) {
        std::vector<PlannedChunk> runs;
        for (const PlannedChunk& planned : plan) {
            if (planned.region == region) {
                if (!planned.leaves) {
                    return std::unexpected("an array is planned both as runs and as one chunk");
                }
                runs.push_back(planned);
            }
        }
        if (auto shaped = layout.region(region, std::move(runs)); !shaped) {
            return std::unexpected(std::move(shaped.error()));
        }
    }
    return std::move(layout).steps();
}

} // namespace cppl::obligations
