// Stored pointers and the storage they own (SPEC.md MEM-070, MEM-071): the
// rules of `Store` and `ReadStored`, and the ghost steps that close a stored
// leaf over what it owns, weaken what it is known to own, and give its leaf
// up.

#include "check_support.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <algorithm>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::resource::detail {
namespace {

constexpr std::string_view kStored = "MEM-070";
constexpr std::string_view kOwned = "MEM-071";

class StoredRule {
  public:
    StoredRule(const FunctionFacts& facts, std::uint32_t index, const NodeProof& proof)
        : facts_(facts),
          function_(*facts.function),
          node_(function_.nodes[index]),
          index_(index),
          proof_(proof),
          state_(proof.input.resources) {}

    Checked<NodeDerivation> run() {
        Checked<void> applied = std::visit(
            [&](const auto& operation) -> Checked<void> {
                using Kind = std::decay_t<decltype(operation)>;
                if constexpr (std::is_same_v<Kind, Store> || std::is_same_v<Kind, ReadStored>) {
                    return apply(operation);
                } else {
                    return fail("an operation reached the stored leaves' rule");
                }
            },
            node_.operation);
        if (!applied) {
            return std::unexpected(std::move(applied.error()));
        }
        derivation_.edges.push_back(NodeState{proof_.input.context, std::move(left_)});
        return std::move(derivation_);
    }

  private:
    const FunctionFacts& facts_;
    const Function& function_;
    const Node& node_;
    std::uint32_t index_;
    const NodeProof& proof_;
    const ResourceState& state_;
    NodeDerivation derivation_;
    ResourceState left_;

    std::unexpected<std::string> fail(std::string_view what) const {
        return refuse("MEM-017", "node " + std::to_string(index_) + ": " + std::string(what));
    }

    std::unexpected<std::string> fail(std::string_view rule, std::string_view what) const {
        return refuse(rule, "node " + std::to_string(index_) + ": " + std::string(what));
    }

    void owe(std::optional<kernel::Proposition> proposition) {
        if (proposition) {
            derivation_.owed.push_back(std::move(*proposition));
        }
    }

    Checked<void> one_normal_edge() const {
        if (node_.edges.size() != 1 || node_.edges.front().kind != EdgeKind::Normal) {
            return fail("lacks the one normal edge its operation leaves by, or has another");
        }
        return {};
    }

    bool assignable(PointerVar pointer) const {
        return pointer.value < function_.pointers && pointer.value >= function_.contract.pointer_parameters;
    }

    Checked<Provenance> designated(PointerVar pointer) const {
        if (pointer.value >= function_.pointers) {
            return fail("names a pointer variable the function does not have");
        }
        const Provenance* fact = provenance_of(state_, pointer);
        if (fact == nullptr) {
            return fail("MEM-013",
                        "pointer variable " + std::to_string(pointer.value) + " designates nothing the state knows of");
        }
        return *fact;
    }

    // What a member leaf of the element the pointer designates owes, as a
    // member's formation does (MEM-013): the element inside the array object.
    Checked<kernel::Term> member_leaf(const Provenance& fact, std::uint32_t leaf) {
        if (leaf >= fact.stride) {
            return fail("names a leaf outside the element its pointer designates");
        }
        owe(owe_at_most(plus(fact.offset, integer(fact.stride)), fact.object_hi));
        return plus(fact.offset, integer(leaf));
    }

    Checked<void> apply(const Store& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        if (!proof_.chunk || *proof_.chunk >= state_.chunks.size()) {
            return fail("names no chunk it holds");
        }
        const Chunk chunk = state_.chunks[*proof_.chunk];
        if (chunk.footprint.region != fact->region || chunk.footprint.generation != fact->generation) {
            return fail("MEM-013", "the chunk named is not of the region and generation the pointer designates");
        }
        if (operation.source.value >= function_.pointers || operation.version.value >= function_.versions ||
            holds_version(state_, operation.version)) {
            return fail("stores a pointer variable the function does not have, or at a version already held");
        }
        if (contents_of(facts_, operation.version)) {
            return fail("MEM-062", "a stored pointer's version has no contents a variable names");
        }
        if (!chunk.permission.is_whole() || chunk.state == ObjectState::Absent) {
            return fail("MEM-011", "a store needs a live leaf held whole");
        }
        if (auto good = one_normal_edge(); !good) {
            return good;
        }
        auto base = member_leaf(*fact, operation.leaf);
        if (!base) {
            return std::unexpected(std::move(base.error()));
        }
        // The chunk taken is exactly the leaf stored to (MEM-070).
        owe(owe_equal(chunk.footprint.lo, *base));
        owe(owe_equal(chunk.footprint.hi, plus(*base, integer(1))));
        left_ = state_;
        erase_at(left_.chunks, *proof_.chunk);
        left_.stored.push_back(
            Stored{Chunk{chunk.footprint, Fraction::whole(), ObjectState::Initialized, operation.version},
                   operation.source, Nullness::Null, std::nullopt});
        return {};
    }

    Checked<void> apply(const ReadStored& operation) {
        auto fact = designated(operation.pointer);
        if (!fact) {
            return std::unexpected(std::move(fact.error()));
        }
        if (!proof_.chunk || *proof_.chunk >= state_.stored.size()) {
            return fail(kStored, "names no stored leaf it holds");
        }
        const Stored stored = state_.stored[*proof_.chunk];
        const Footprint& holder = stored.holder.footprint;
        if (holder.region != fact->region || holder.generation != fact->generation) {
            return fail("MEM-013", "the stored leaf named is not of the region and generation the pointer "
                                   "designates");
        }
        if (!assignable(operation.target)) {
            return fail("reads a pointer into a parameter or a variable the function does not have");
        }
        if (auto good = one_normal_edge(); !good) {
            return good;
        }
        auto base = member_leaf(*fact, operation.leaf);
        if (!base) {
            return std::unexpected(std::move(base.error()));
        }
        owe(owe_equal(holder.lo, *base));
        left_ = state_;
        if (stored.opened) {
            return read_open(operation.target, *stored.opened);
        }
        if (!stored.owns) {
            return fail(kOwned, "a closed stored leaf lacks its ownership description");
        }
        if (auto good = overwrite_pointer(left_, operation.target); !good) {
            return good;
        }
        if (stored.nullness == Nullness::Null) {
            left_.null.push_back(operation.target);
            return {};
        }
        return open_owned(operation, *proof_.chunk, *stored.owns, stored.nullness == Nullness::MaybeNull);
    }

    // An open leaf holds its pointer's value: the target gets that value's
    // facts, and no resource moves (MEM-070).
    Checked<void> read_open(PointerVar target, PointerVar opener) {
        if (target == opener) {
            return {};
        }
        if (auto good = overwrite_pointer(left_, target); !good) {
            return good;
        }
        for (const auto& known : state_.provenance) {
            if (known.pointer == opener) {
                Provenance copied = known;
                copied.pointer = target;
                left_.provenance.push_back(std::move(copied));
            }
        }
        if (contains(state_.null, opener)) {
            left_.null.push_back(target);
        }
        return {};
    }

    // A closed leaf that may own storage opens with the value read: the
    // storage it owns, in a region mentioned nowhere, with its owned
    // authority, guarded by the target where it may be null (MEM-071).
    Checked<void> open_owned(const ReadStored& operation, std::uint32_t at, const Ownership& owns, bool maybe) {
        const RegionVar region = operation.region;
        if (region.value >= function_.regions || region.value < function_.contract.regions ||
            state_mentions(state_, region)) {
            return fail("MEM-008", "the region a stored leaf's storage opens in is the contract's, or already "
                                   "mentioned");
        }
        if (operation.version.value >= function_.versions || holds_version(state_, operation.version) ||
            established(facts_, operation.version) || contents_of(facts_, operation.version)) {
            return fail(kOwned, "owned storage opens at a version already held, established or named");
        }
        const kernel::Term leaves = integer(owns.leaves);
        const Provenance opened{operation.target, region, Generation{0}, integer(0), integer(0), leaves, owns.stride};
        const Chunk chunk{Footprint{region, Generation{0}, integer(0), leaves}, Fraction::whole(), owns.state,
                          operation.version};
        const ReleaseToken token{region, owns.form, owns.deallocator, true};
        const RegionExtent extent{region, leaves, StorageKind::Dynamic};
        if (maybe) {
            left_.guarded.push_back(Guarded{operation.target, opened, {chunk}, {token}, {extent}});
        } else {
            left_.chunks.push_back(chunk);
            left_.releases.push_back(token);
            left_.provenance.push_back(opened);
            left_.extents.push_back(extent);
        }
        Stored& now = left_.stored[at];
        now.opened = operation.target;
        now.nullness = Nullness::Null;
        now.owns.reset();
        return {};
    }
};

// Closes a leaf open with a pointer that designates the start of a whole
// dynamic block: the block's chunk and authority move into the leaf, and
// every fact of its region goes, so no other name reaches it (MEM-071).
Checked<void> close_owned(ResourceState& state, const Close& step, const Provenance& fact,
                          std::vector<kernel::Proposition>& owed) {
    if (!step.chunk || !step.token || *step.chunk >= state.chunks.size() || *step.token >= state.releases.size()) {
        return refuse(kOwned, "closes a stored leaf over no chunk or no authority it holds");
    }
    const Ownership& owns = step.owns;
    const Chunk chunk = state.chunks[*step.chunk];
    const ReleaseToken token = state.releases[*step.token];
    if (chunk.footprint.region != fact.region || chunk.footprint.generation != fact.generation ||
        !chunk.permission.is_whole() || chunk.state == ObjectState::Absent || chunk.state < owns.state) {
        return refuse(kOwned, "the chunk a stored leaf closes over is not the whole storage its pointer "
                              "designates, live in the state it owns");
    }
    if (token.region != fact.region || token.form != owns.form || token.deallocator != owns.deallocator ||
        fact.stride != owns.stride) {
        return refuse(kOwned, "the authority a stored leaf closes over is not of the region, form and "
                              "deallocator it owns, or the stride differs");
    }
    const auto extent = std::find_if(state.extents.begin(), state.extents.end(),
                                     [&](const RegionExtent& known) { return known.region == fact.region; });
    if (extent == state.extents.end() || extent->storage != StorageKind::Dynamic) {
        return refuse(kOwned, "a stored leaf owns only dynamic storage of a known extent");
    }
    const kernel::Term leaves = integer(owns.leaves);
    for (auto proposition : {owe_equal(fact.offset, integer(0)), owe_equal(fact.object_lo, integer(0)),
                             owe_equal(fact.object_hi, leaves), owe_equal(chunk.footprint.lo, integer(0)),
                             owe_equal(chunk.footprint.hi, leaves), owe_equal(extent->leaves, leaves)}) {
        if (proposition) {
            owed.push_back(std::move(*proposition));
        }
    }
    const RegionVar region = fact.region;
    erase_at(state.chunks, *step.chunk);
    erase_at(state.releases, *step.token);
    std::erase_if(state.provenance, [&](const Provenance& known) { return known.region == region; });
    std::erase_if(state.extents, [&](const RegionExtent& known) { return known.region == region; });
    if (state_mentions(state, region)) {
        return refuse(kOwned, "the storage a stored leaf closes over is still held or named elsewhere");
    }
    return {};
}

} // namespace

bool ownership_well_formed(const Ownership& owns) {
    return owns.leaves >= 1 && owns.stride >= 1 && owns.leaves % owns.stride == 0 &&
           owns.state != ObjectState::Absent && owns.state <= ObjectState::Initialized &&
           owns.form > ReleaseForm::ScopeEnd && owns.form <= ReleaseForm::Custom &&
           (owns.form == ReleaseForm::Custom) == !owns.deallocator.empty();
}

Checked<NodeDerivation> derive_stored(const FunctionFacts& facts, std::uint32_t index, const NodeProof& proof) {
    StoredRule rule(facts, index, proof);
    return rule.run();
}

Checked<void> close_stored(ResourceState& state, const Close& step, std::vector<kernel::Proposition>& owed) {
    const auto opened = step.stored < state.stored.size() ? state.stored[step.stored].opened : std::nullopt;
    if (!opened) {
        return refuse(kOwned, "closes no stored leaf, or one already closed");
    }
    if (!ownership_well_formed(step.owns)) {
        return refuse(kOwned, "a stored leaf owns whole live elements of a dynamic release form, or nothing");
    }
    const PointerVar opener = *opened;
    if (std::any_of(state.guarded.begin(), state.guarded.end(),
                    [&](const Guarded& guarded) { return guarded.pointer == opener; })) {
        return refuse(kOwned, "a stored leaf closes only once the pointer it holds is tested for null");
    }
    Nullness nullness = Nullness::NotNull;
    if (contains(state.null, opener)) {
        if (step.chunk || step.token) {
            return refuse(kOwned, "a stored null pointer owns nothing");
        }
        nullness = Nullness::Null;
    } else {
        const Provenance* fact = provenance_of(state, opener);
        if (fact == nullptr) {
            return refuse("MEM-013", "a stored leaf closes over a pointer the state knows nothing of");
        }
        if (auto good = close_owned(state, step, Provenance(*fact), owed); !good) {
            return good;
        }
    }
    Stored& stored = state.stored[step.stored];
    stored.opened.reset();
    stored.nullness = nullness;
    stored.owns = step.owns;
    return {};
}

Checked<void> weaken_stored(ResourceState& state, const Weaken& step) {
    if (step.stored >= state.stored.size() || !state.stored[step.stored].owns ||
        state.stored[step.stored].nullness == Nullness::MaybeNull) {
        return refuse(kOwned, "weakens no closed stored leaf, or one already maybe null");
    }
    state.stored[step.stored].nullness = Nullness::MaybeNull;
    return {};
}

Checked<void> unhold_stored(const FunctionFacts& facts, ResourceState& state, const Unhold& step) {
    if (step.stored >= state.stored.size()) {
        return refuse(kOwned, "gives up no stored leaf");
    }
    const Stored& stored = state.stored[step.stored];
    if (stored.owns && stored.nullness != Nullness::Null) {
        return refuse(kOwned, "a stored leaf that may own storage is given up only by opening it and releasing, "
                              "closing or handing over what it owns");
    }
    // The holder comes back an initialized chunk at its version, and what it
    // holds is the pointer stored, no value a variable names (MEM-062). No
    // rule gives a holder such a version; a node no edge reaches may state one.
    if (contents_of(facts, stored.holder.version)) {
        return refuse("MEM-062", "a stored leaf is given up only at a version whose contents no variable names");
    }
    state.chunks.push_back(stored.holder);
    erase_at(state.stored, step.stored);
    return {};
}

bool holds_owned(const Guarded& guarded) {
    return std::any_of(guarded.releases.begin(), guarded.releases.end(),
                       [](const ReleaseToken& token) { return token.owned; });
}

} // namespace cppl::resource::detail
