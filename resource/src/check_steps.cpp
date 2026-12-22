// Ghost steps and the arrival at an edge's target (SPEC.md MEM-018,
// MEM-020). A step consumes atoms where they stand and appends what it
// produces; none creates authority.

#include "check_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::resource::detail {
namespace {

constexpr std::string_view kSteps = "MEM-018";

class Steps {
  public:
    Steps(const FunctionFacts& facts, const NodeState& from) : facts_(facts), state_(from.resources) {
        derivation_.state.context = from.context;
    }

    Checked<EdgeDerivation> run(std::span<const GhostStep> steps) {
        if (steps.size() > kMaxSteps) {
            return refuse("MEM-021", "an edge states more ghost steps than the checker's bound");
        }
        for (std::size_t index = 0; index < steps.size(); ++index) {
            Checked<void> applied = std::visit([&](const auto& step) { return apply(step); }, steps[index]);
            if (!applied) {
                return std::unexpected("ghost step " + std::to_string(index) + ": " + applied.error());
            }
        }
        derivation_.state.resources = std::move(state_);
        return std::move(derivation_);
    }

  private:
    const FunctionFacts& facts_;
    ResourceState state_;
    EdgeDerivation derivation_;

    void owe(std::optional<kernel::Proposition> proposition) {
        if (proposition) {
            derivation_.owed.push_back(std::move(*proposition));
        }
    }

    bool chunk(std::uint32_t index) const {
        return index < state_.chunks.size();
    }

    // Removes two chunks, the later first so the earlier stays where it is.
    void erase_two(std::uint32_t first, std::uint32_t second) {
        erase_at(state_.chunks, std::max(first, second));
        erase_at(state_.chunks, std::min(first, second));
    }

    // A version a step may give contents: the function's, and none a write,
    // a beginning or an end establishes, so a read never takes another
    // path's contents for its own, and none a variable names, so the joined
    // contents are unknown (MEM-062).
    bool join_version(Version version) const {
        return version.value < facts_.function->versions && !established(facts_, version) &&
               !contents_of(facts_, version);
    }

    Checked<void> apply(const SplitRange& step) {
        if (!chunk(step.chunk) || !in_scope(step.at, static_cast<std::uint32_t>(facts_.function->logical.size()))) {
            return refuse(kSteps, "a split of no chunk, or at a term over a variable the function does not have");
        }
        const Chunk whole = state_.chunks[step.chunk];
        owe(owe_at_most(whole.footprint.lo, step.at));
        owe(owe_at_most(step.at, whole.footprint.hi));
        Chunk low = whole;
        Chunk high = whole;
        low.footprint.hi = step.at;
        high.footprint.lo = step.at;
        erase_at(state_.chunks, step.chunk);
        state_.chunks.push_back(std::move(low));
        state_.chunks.push_back(std::move(high));
        return {};
    }

    Checked<void> apply(const JoinRange& step) {
        if (!chunk(step.first) || !chunk(step.second) || step.first == step.second) {
            return refuse(kSteps, "a join of no chunk, or of one chunk with itself");
        }
        const Chunk low = state_.chunks[step.first];
        const Chunk high = state_.chunks[step.second];
        if (low.footprint.region != high.footprint.region || low.footprint.generation != high.footprint.generation ||
            !(low.footprint.hi == high.footprint.lo) || low.permission != high.permission || low.state != high.state) {
            return refuse(kSteps, "a join of chunks that are not adjacent, or of another region, generation, "
                                  "permission or state");
        }
        Version version = low.version;
        if (low.version != high.version) {
            if (!join_version(step.version) || holds_version(state_, step.version)) {
                return refuse(kSteps, "joined contents of two versions get a version already held or established");
            }
            version = step.version;
        } else if (step.version != low.version) {
            return refuse(kSteps, "a join of one version names another");
        }
        Chunk joined = low;
        joined.footprint.hi = high.footprint.hi;
        joined.version = version;
        erase_two(step.first, step.second);
        state_.chunks.push_back(std::move(joined));
        return {};
    }

    Checked<void> apply(const SplitPermission& step) {
        if (!chunk(step.chunk)) {
            return refuse(kSteps, "a split of no chunk");
        }
        Chunk share = state_.chunks[step.chunk];
        const auto halved = half(share.permission);
        if (!halved) {
            return refuse("MEM-021", "a permission split past the checker's bound");
        }
        share.permission = *halved;
        erase_at(state_.chunks, step.chunk);
        state_.chunks.push_back(share);
        state_.chunks.push_back(std::move(share));
        return {};
    }

    Checked<void> apply(const JoinPermission& step) {
        if (!chunk(step.first) || !chunk(step.second) || step.first == step.second) {
            return refuse(kSteps, "a join of no chunk, or of one chunk with itself");
        }
        Chunk first = state_.chunks[step.first];
        const Chunk& second = state_.chunks[step.second];
        if (!(first.footprint == second.footprint) || first.state != second.state || first.version != second.version) {
            return refuse(kSteps, "a join of shares of different places, states or versions");
        }
        const auto total = sum(first.permission, second.permission);
        if (!total) {
            return refuse("MEM-010", "shares joined to more than the whole");
        }
        first.permission = *total;
        erase_two(step.first, step.second);
        state_.chunks.push_back(std::move(first));
        return {};
    }

    Checked<void> apply(const Forget& step) {
        // An indeterminate chunk of no leaf holds no object to read, and is
        // as well initialized: owed that its range is empty (MEM-018, MEM-061).
        if (chunk(step.chunk) && state_.chunks[step.chunk].state == ObjectState::Indeterminate) {
            Chunk empty = state_.chunks[step.chunk];
            owe(owe_at_most(empty.footprint.hi, empty.footprint.lo));
            empty.state = ObjectState::Initialized;
            erase_at(state_.chunks, step.chunk);
            state_.chunks.push_back(std::move(empty));
            return {};
        }
        if (!chunk(step.chunk) || state_.chunks[step.chunk].state != ObjectState::Initialized) {
            return refuse(kSteps, "forgets no initialized or indeterminate chunk");
        }
        Chunk forgotten = state_.chunks[step.chunk];
        forgotten.state = ObjectState::Indeterminate;
        erase_at(state_.chunks, step.chunk);
        state_.chunks.push_back(std::move(forgotten));
        return {};
    }

    Checked<void> apply(const DropChunk& step) {
        if (!chunk(step.chunk)) {
            return refuse(kSteps, "drops no chunk");
        }
        erase_at(state_.chunks, step.chunk);
        return {};
    }

    Checked<void> apply(const DropRelease& step) {
        if (step.token >= state_.releases.size()) {
            return refuse(kSteps, "drops no authority");
        }
        // What a stored leaf owned is never leaked (MEM-071).
        if (state_.releases[step.token].owned) {
            return refuse("MEM-071", "drops the authority of storage a stored leaf owned");
        }
        erase_at(state_.releases, step.token);
        return {};
    }

    Checked<void> apply(const DropGuarded& step) {
        if (step.guarded >= state_.guarded.size()) {
            return refuse(kSteps, "drops no guarded resource");
        }
        if (holds_owned(state_.guarded[step.guarded])) {
            return refuse("MEM-071", "drops guarded storage a stored leaf owned");
        }
        erase_at(state_.guarded, step.guarded);
        return {};
    }

    Checked<void> apply(const Revise& step) {
        // A join a variable names owes that it is what the chunk holds (MEM-062).
        if (chunk(step.chunk) && contents_of(facts_, step.version)) {
            auto owed = revised_contents(facts_, state_, state_.chunks[step.chunk], step.version);
            if (!owed) {
                return std::unexpected(std::move(owed.error()));
            }
            owe(std::move(*owed));
        } else if (!chunk(step.chunk) || !join_version(step.version)) {
            return refuse(kSteps, "revises no chunk, or to a version a write, beginning or end establishes");
        }
        Chunk revised = state_.chunks[step.chunk];
        revised.version = step.version;
        erase_at(state_.chunks, step.chunk);
        state_.chunks.push_back(std::move(revised));
        return {};
    }

    // Stored leaves (check_stored.cpp, MEM-071).
    Checked<void> apply(const Close& step) {
        return close_stored(state_, step, derivation_.owed);
    }

    Checked<void> apply(const Weaken& step) {
        return weaken_stored(state_, step);
    }

    Checked<void> apply(const Unhold& step) {
        return unhold_stored(facts_, state_, step);
    }
};

} // namespace

Checked<EdgeDerivation> apply_steps(const FunctionFacts& facts, const NodeState& from,
                                    std::span<const GhostStep> steps) {
    Steps run(facts, from);
    return run.run(steps);
}

} // namespace cppl::resource::detail

namespace cppl::resource {

std::expected<std::vector<kernel::Proposition>, std::string> arrive(const NodeState& arrived, const NodeState& target) {
    if (!detail::same_linear(arrived.resources, target.resources)) {
        return detail::refuse(detail::kSteps,
                              "an edge arrives holding other chunks, authorities or guarded resources than "
                              "its target starts from");
    }
    if (!detail::facts_within(target.resources, arrived.resources)) {
        return detail::refuse(detail::kSteps, "an edge's target starts from a fact the edge does not establish");
    }
    std::vector<kernel::Proposition> owed;
    for (const auto& member : target.context) {
        if (!detail::contains(arrived.context, member)) {
            owed.push_back(member);
        }
    }
    return owed;
}

} // namespace cppl::resource
