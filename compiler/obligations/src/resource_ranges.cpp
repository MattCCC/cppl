// The ghost steps that bring an array's chunks to runs the lowering planned
// with a bound that is a term (SPEC.md MEM-018, MEM-057, MEM-061): the runs of
// a loop's head whose elements below the counter are initialized. The steps
// are only proposed here, chosen by what the compilation's kernel proves of
// the node's context; the checker replays each of them by its own rule and
// owes every bound a split moves and the emptiness of every range an
// indeterminate chunk is made initialized over.

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/obligations/resource_certificate.hpp"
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
#include <utility>
#include <vector>

namespace cppl::obligations {
namespace {

kernel::Term lower_bound(const PlannedLeaves& leaves) {
    return leaves.from.value_or(resource::integer(leaves.lo));
}

kernel::Term upper_bound(const PlannedLeaves& leaves) {
    return leaves.to.value_or(resource::integer(leaves.hi));
}

bool literal(const resource::Chunk& chunk) {
    return resource::integer_value(chunk.footprint.lo).has_value() &&
           resource::integer_value(chunk.footprint.hi).has_value();
}

// The chunks a state holds, changed as the checker changes them: a step
// consumes atoms where they stand and appends what it produces.
class Ranges {
  public:
    Ranges(const resource::Function& function, const resource::NodeState& from, const Entailment* entails)
        : function_(function),
          context_(from.context),
          entails_(entails),
          chunks_(from.resources.chunks) {}

    std::expected<void, std::string> region(resource::RegionVar region, const std::vector<PlannedChunk>& runs) {
        std::vector<kernel::Term> bounds;
        for (std::size_t index = 0; index < runs.size(); ++index) {
            if (index > 0 && !(upper_bound(*runs[index - 1].leaves) == lower_bound(*runs[index].leaves))) {
                return std::unexpected("the runs planned for an array do not follow one another");
            }
            if (index == 0) {
                bounds.push_back(lower_bound(*runs[index].leaves));
            }
            bounds.push_back(upper_bound(*runs[index].leaves));
        }
        std::optional<kernel::Term> previous;
        for (const kernel::Term& bound : bounds) {
            if (auto placed = place(region, bound, bounds, previous); !placed) {
                return placed;
            }
            previous = bound;
        }
        for (std::size_t index = chunks_.size(); index-- > 0;) {
            if (chunks_[index].footprint.region == region && chunks_[index].footprint.lo == chunks_[index].footprint.hi) {
                drop(index);
            }
        }
        std::vector<resource::Chunk> shaped;
        for (const PlannedChunk& run : runs) {
            auto made = shape(region, run);
            if (!made) {
                return std::unexpected(std::move(made.error()));
            }
            shaped.push_back(std::move(*made));
        }
        // What lies outside every planned run is left over from a bound moved,
        // and is given up where it is empty.
        for (std::size_t index = chunks_.size(); index-- > 0;) {
            const resource::Chunk& chunk = chunks_[index];
            if (chunk.footprint.region != region || std::ranges::find(shaped, chunk) != shaped.end()) {
                continue;
            }
            if (!at_most(chunk.footprint.hi, chunk.footprint.lo)) {
                return std::unexpected("a chunk of an array lies outside the runs planned for it");
            }
            drop(index);
        }
        return {};
    }

    std::vector<resource::GhostStep> steps() && {
        return std::move(steps_);
    }

  private:
    const resource::Function& function_;
    const std::vector<kernel::Proposition>& context_;
    const Entailment* entails_;
    std::vector<resource::Chunk> chunks_;
    std::vector<resource::GhostStep> steps_;

    bool proves(const kernel::Proposition& proposition) const {
        return entails_ != nullptr && (*entails_)(resource::closure(function_, context_, proposition));
    }

    // Whether `left <= right`: by their spelling, as the checker settles it,
    // and otherwise by the kernel.
    bool at_most(const kernel::Term& left, const kernel::Term& right) const {
        const auto owed = resource::owe_at_most(left, right);
        if (!owed) {
            return true;
        }
        if (resource::integer_value(left) && resource::integer_value(right)) {
            return false;
        }
        return proves(*owed);
    }

    std::optional<std::size_t> find(const resource::Chunk& chunk) const {
        const auto found = std::ranges::find(chunks_, chunk);
        if (found == chunks_.end()) {
            return std::nullopt;
        }
        return static_cast<std::size_t>(found - chunks_.begin());
    }

    void replace(std::size_t index, resource::Chunk chunk) {
        chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(index));
        chunks_.push_back(std::move(chunk));
    }

    void split(std::size_t index, const kernel::Term& at) {
        resource::Chunk low = chunks_[index];
        resource::Chunk high = chunks_[index];
        low.footprint.hi = at;
        high.footprint.lo = at;
        steps_.emplace_back(resource::SplitRange{static_cast<std::uint32_t>(index), at});
        chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(index));
        chunks_.push_back(std::move(low));
        chunks_.push_back(std::move(high));
    }

    void drop(std::size_t index) {
        steps_.emplace_back(resource::DropChunk{static_cast<std::uint32_t>(index)});
        chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(index));
    }

    // Makes `bound` a bound of a chunk of `region`: one already is; or a held
    // bound no run is planned at, which the kernel proves equal to it, is
    // moved to it, the two ranges between them dropped as empty; or the chunk
    // the kernel proves it within is cut there, the first such of those that
    // follow one another from `previous`, the bound placed before it.
    std::expected<void, std::string> place(resource::RegionVar region, const kernel::Term& bound,
                                           const std::vector<kernel::Term>& planned,
                                           const std::optional<kernel::Term>& previous) {
        const auto of_region = [&](const resource::Chunk& chunk) { return chunk.footprint.region == region; };
        if (std::ranges::any_of(chunks_, [&](const resource::Chunk& chunk) {
                return of_region(chunk) && (chunk.footprint.lo == bound || chunk.footprint.hi == bound);
            })) {
            return {};
        }
        for (const resource::Chunk& chunk : chunks_) {
            if (!of_region(chunk)) {
                continue;
            }
            for (const kernel::Term& held : {chunk.footprint.lo, chunk.footprint.hi}) {
                if (std::ranges::find(planned, held) == planned.end() && at_most(held, bound) &&
                    at_most(bound, held)) {
                    move_bound(region, held, bound);
                    return {};
                }
            }
        }
        std::optional<kernel::Term> at = previous;
        for (std::size_t walked = 0; walked <= chunks_.size(); ++walked) {
            const auto next = std::ranges::find_if(chunks_, [&](const resource::Chunk& chunk) {
                return of_region(chunk) && (!at.has_value() || chunk.footprint.lo == *at) &&
                       (at.has_value() || (at_most(chunk.footprint.lo, bound) && at_most(bound, chunk.footprint.hi)));
            });
            if (next == chunks_.end()) {
                break;
            }
            if (!at.has_value() || (at_most(next->footprint.lo, bound) && at_most(bound, next->footprint.hi))) {
                split(static_cast<std::size_t>(next - chunks_.begin()), bound);
                return {};
            }
            at = next->footprint.hi;
        }
        return std::unexpected("a bound planned for an array lies in no chunk held of it");
    }

    void move_bound(resource::RegionVar region, const kernel::Term held, const kernel::Term bound) {
        const auto ending = std::ranges::find_if(chunks_, [&](const resource::Chunk& chunk) {
            return chunk.footprint.region == region && chunk.footprint.hi == held;
        });
        if (ending != chunks_.end()) {
            split(static_cast<std::size_t>(ending - chunks_.begin()), bound);
            drop(chunks_.size() - 1);
        }
        const auto starting = std::ranges::find_if(chunks_, [&](const resource::Chunk& chunk) {
            return chunk.footprint.region == region && chunk.footprint.lo == held;
        });
        if (starting != chunks_.end()) {
            split(static_cast<std::size_t>(starting - chunks_.begin()), bound);
            drop(chunks_.size() - 2);
        }
    }

    // The chunks from the run's lower bound to its upper one, each given the
    // run's state and version, joined into one, the lowest first.
    std::expected<resource::Chunk, std::string> shape(resource::RegionVar region, const PlannedChunk& run) {
        const kernel::Term lo = lower_bound(*run.leaves);
        const kernel::Term hi = upper_bound(*run.leaves);
        std::vector<resource::Chunk> pieces;
        for (kernel::Term at = lo; !(at == hi);) {
            const auto next = std::ranges::find_if(chunks_, [&](const resource::Chunk& chunk) {
                return chunk.footprint.region == region && chunk.footprint.lo == at &&
                       std::ranges::find(pieces, chunk) == pieces.end();
            });
            if (next == chunks_.end() || pieces.size() > chunks_.size()) {
                return std::unexpected("the chunks of an array do not cover a run planned for it");
            }
            pieces.push_back(*next);
            at = next->footprint.hi;
        }
        if (pieces.empty()) {
            return std::unexpected("a run planned for an array covers no chunk held of it");
        }
        for (resource::Chunk& piece : pieces) {
            auto index = find(piece);
            if (!index) {
                return std::unexpected("a chunk of an array was lost while it was laid out");
            }
            resource::Chunk changed = piece;
            if (piece.state == resource::ObjectState::Initialized &&
                run.state == resource::ObjectState::Indeterminate) {
                changed.state = resource::ObjectState::Indeterminate;
            } else if (piece.state == resource::ObjectState::Indeterminate &&
                       run.state == resource::ObjectState::Initialized &&
                       at_most(piece.footprint.hi, piece.footprint.lo)) {
                // An empty range holds no object to read (MEM-018).
                changed.state = resource::ObjectState::Initialized;
            } else if (piece.state != run.state) {
                return std::unexpected("a chunk of an array cannot be brought to the state planned for it");
            }
            if (changed.state != piece.state) {
                steps_.emplace_back(resource::Forget{static_cast<std::uint32_t>(*index)});
                replace(*index, changed);
                index = chunks_.size() - 1;
            }
            if (changed.version != run.version) {
                changed.version = run.version;
                steps_.emplace_back(resource::Revise{static_cast<std::uint32_t>(*index), run.version});
                replace(*index, changed);
            }
            piece = changed;
        }
        resource::Chunk whole = pieces.front();
        for (std::size_t next = 1; next < pieces.size(); ++next) {
            const auto low = find(whole);
            const auto high = find(pieces[next]);
            if (!low || !high) {
                return std::unexpected("a chunk of an array was lost while it was laid out");
            }
            steps_.emplace_back(resource::JoinRange{static_cast<std::uint32_t>(*low), static_cast<std::uint32_t>(*high),
                                                    run.version});
            chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(std::max(*low, *high)));
            chunks_.erase(chunks_.begin() + static_cast<std::ptrdiff_t>(std::min(*low, *high)));
            whole.footprint.hi = pieces[next].footprint.hi;
            chunks_.push_back(whole);
        }
        return whole;
    }
};

} // namespace

std::expected<std::vector<resource::GhostStep>, std::string> layout_steps(const resource::Function& function,
                                                                          const resource::NodeState& from,
                                                                          std::span<const PlannedChunk> plan,
                                                                          const Entailment* entails) {
    std::vector<resource::RegionVar> regions;
    bool terms = false;
    for (const PlannedChunk& planned : plan) {
        if (!planned.leaves) {
            continue;
        }
        terms = terms || planned.leaves->from.has_value() || planned.leaves->to.has_value();
        if (std::ranges::find(regions, planned.region) == regions.end()) {
            regions.push_back(planned.region);
        }
    }
    for (const resource::Chunk& chunk : from.resources.chunks) {
        terms = terms || (std::ranges::find(regions, chunk.footprint.region) != regions.end() && !literal(chunk));
    }
    if (!terms) {
        return layout_steps(from.resources, plan);
    }
    Ranges ranges(function, from, entails);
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
        if (auto shaped = ranges.region(region, runs); !shaped) {
            return std::unexpected(std::move(shaped.error()));
        }
    }
    return std::move(ranges).steps();
}

} // namespace cppl::obligations
