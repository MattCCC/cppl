#include "cppl/obligations/resource_certificate.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

namespace {

using resource::NodeState;

bool takes_a_chunk(const resource::Operation& operation) {
    return std::holds_alternative<resource::Begin>(operation) || std::holds_alternative<resource::Read>(operation) ||
           std::holds_alternative<resource::ReadPointer>(operation) ||
           std::holds_alternative<resource::Write>(operation) || std::holds_alternative<resource::End>(operation) ||
           std::holds_alternative<resource::Release>(operation) ||
           std::holds_alternative<resource::Launder>(operation) ||
           std::holds_alternative<resource::Offset>(operation) || std::holds_alternative<resource::Member>(operation);
}

const resource::Chunk* chunk_of(const resource::ResourceState& state, resource::RegionVar region) {
    const auto found = std::ranges::find_if(
        state.chunks, [&](const resource::Chunk& chunk) { return chunk.footprint.region == region; });
    return found == state.chunks.end() ? nullptr : &*found;
}

// The pointer an operation that takes a chunk goes through.
resource::PointerVar pointer_of(const resource::Operation& operation) {
    return std::visit(
        [](const auto& op) -> resource::PointerVar {
            using Op = std::decay_t<decltype(op)>;
            if constexpr (std::is_same_v<Op, resource::Begin>) {
                return op.storage;
            } else if constexpr (requires { op.pointer; }) {
                return op.pointer;
            } else {
                return resource::PointerVar{};
            }
        },
        operation);
}

// The region the pointer of `operation` designates, where `state` knows it.
std::optional<resource::RegionVar> region_of(const resource::Operation& operation,
                                             const resource::ResourceState& state) {
    const resource::PointerVar pointer = pointer_of(operation);
    const auto fact = std::ranges::find_if(state.provenance,
                                           [&](const resource::Provenance& known) { return known.pointer == pointer; });
    if (fact == state.provenance.end()) {
        return std::nullopt;
    }
    return fact->region;
}

// The pointer variable `operation` gives a value, if any.
std::optional<resource::PointerVar> assigned_pointer(const resource::Operation& operation) {
    return std::visit(
        [](const auto& op) -> std::optional<resource::PointerVar> {
            using Op = std::decay_t<decltype(op)>;
            if constexpr (requires { op.result; }) {
                if constexpr (std::is_same_v<std::decay_t<decltype(op.result)>, resource::PointerVar>) {
                    return op.result;
                }
            }
            if constexpr (std::is_same_v<Op, resource::ReadPointer>) {
                return op.target;
            }
            return std::nullopt;
        },
        operation);
}

class Producer {
  public:
    Producer(resource::Certificate& document, const kernel::Context& definitions, std::size_t function,
             std::span<const std::vector<PlannedChunk>> plan, std::uint32_t first)
        : document_(document),
          definitions_(definitions),
          index_(function),
          plan_(plan),
          first_(first) {}

    std::expected<ProducedCertificate, std::string> run() {
        const resource::Function& function = program();
        const std::size_t count = function.nodes.size();
        // A zero-node function has no entry state and must be refused, rather
        // than writing to known_[0] of an empty vector. This is a producer
        // check, not an assumption the certificate checker may rely on.
        if (count == 0) {
            return std::unexpected("the resource program of function " + function.contract.symbol +
                                   " has no entry node");
        }
        if (plan_.size() != count) {
            return std::unexpected("the plan of function " + function.contract.symbol +
                                   " does not have one entry for each node");
        }
        std::vector<std::uint32_t> arrivals(count, 0);
        for (const resource::Node& node : function.nodes) {
            for (const resource::Edge& edge : node.edges) {
                if (edge.target >= count) {
                    return std::unexpected("an edge of function " + function.contract.symbol + " leads to no node");
                }
                ++arrivals[edge.target];
            }
        }
        meets_.resize(count);
        for (std::size_t node = 0; node < count; ++node) {
            meets_[node] = node == 0 || arrivals[node] > 1;
        }
        dynamic_.assign(function.regions, false);
        for (const resource::Node& node : function.nodes) {
            const auto* acquire = std::get_if<resource::Acquire>(&node.operation);
            if (acquire != nullptr && acquire->storage == resource::StorageKind::Dynamic &&
                acquire->region.value < dynamic_.size()) {
                dynamic_[acquire->region.value] = true;
            }
        }
        known_.assign(count, std::nullopt);
        known_[0] = NodeState{function.contract.preconditions, function.contract.pre};
        nodes_.assign(count, resource::NodeProof{});
        edges_.assign(count, {});
        std::vector<bool> done(count, false);
        for (bool progress = true; progress;) {
            progress = false;
            for (std::uint32_t node = 0; node < count; ++node) {
                if (done[node] || !known_[node]) {
                    continue;
                }
                done[node] = true;
                progress = true;
                if (auto produced = produce_node(node); !produced) {
                    return std::unexpected(std::move(produced.error()));
                }
            }
        }
        if (!std::ranges::all_of(done, [](bool value) { return value; })) {
            return std::unexpected("a node of function " + function.contract.symbol + " is reached by no edge");
        }
        resource::FunctionCertificate& certificate = document_.functions[index_];
        certificate.nodes = std::move(nodes_);
        certificate.edges.clear();
        for (auto& proofs : edges_) {
            for (auto& proof : proofs) {
                certificate.edges.push_back(std::move(proof));
            }
        }
        return std::move(produced_);
    }

  private:
    const resource::Function& program() const {
        return document_.functions[index_].program;
    }

    std::string where(std::uint32_t node) const {
        return "node " + std::to_string(node) + " of " + program().contract.symbol;
    }

    // Each proposition owed, met by the context where it is a member and
    // otherwise cited as an evidence obligation stating its closure.
    std::expected<std::vector<resource::Discharge>, std::string> discharge(
        const std::vector<kernel::Proposition>& context, const std::vector<kernel::Proposition>& owed) {
        std::vector<resource::Discharge> discharges;
        for (const kernel::Proposition& proposition : owed) {
            const auto member = std::ranges::find(context, proposition);
            if (member != context.end()) {
                discharges.emplace_back(resource::FromContext{static_cast<std::uint32_t>(member - context.begin())});
                continue;
            }
            // Evidence positions are serialized in uint32_t. An overflowing
            // producer index must refuse before creating a certificate: a
            // wrapped index could otherwise cite an unrelated earlier proof.
            if (produced_.obligations.size() >= std::numeric_limits<std::uint32_t>::max() - first_) {
                return std::unexpected("the resource certificate exceeds representable evidence indices");
            }
            discharges.emplace_back(
                resource::FromEvidence{first_ + static_cast<std::uint32_t>(produced_.obligations.size())});
            produced_.obligations.push_back(resource::closure(program(), context, proposition));
        }
        return discharges;
    }

    // The node's rule, with the chunk it takes: the one chunk of the input the
    // rule accepts. The chunks of the region the operation's pointer
    // designates are tried last, so a refusal is the rule's for one of them;
    // with no chunk held, chunk 0 is tried still, so the rule says why.
    std::expected<resource::NodeDerivation, std::string> derive(std::uint32_t node, resource::NodeProof& proof) {
        const resource::Operation& operation = program().nodes[node].operation;
        if (!takes_a_chunk(operation)) {
            return resource::derive_node(document_, definitions_, index_, node, proof);
        }
        const auto& chunks = proof.input.resources.chunks;
        const std::optional<resource::RegionVar> designated = region_of(operation, proof.input.resources);
        std::vector<std::uint32_t> order;
        for (std::uint32_t chunk = 0; chunk < chunks.size(); ++chunk) {
            if (!designated || chunks[chunk].footprint.region != *designated) {
                order.push_back(chunk);
            }
        }
        for (std::uint32_t chunk = 0; chunk < chunks.size(); ++chunk) {
            if (designated && chunks[chunk].footprint.region == *designated) {
                order.push_back(chunk);
            }
        }
        if (order.empty()) {
            order.push_back(0);
        }
        std::string refusal;
        for (const std::uint32_t chunk : order) {
            proof.chunk = chunk;
            auto derived = resource::derive_node(document_, definitions_, index_, node, proof);
            if (derived) {
                return derived;
            }
            refusal = std::move(derived.error());
        }
        proof.chunk.reset();
        return std::unexpected(std::move(refusal));
    }

    // The ghost steps by which an edge into `target` gives up dynamic storage
    // the function acquired: at an exit, every chunk, release authority and
    // guarded resource of it still held, which is a leak; where `target`
    // gives a pointer another value, what that pointer guards. A leak is
    // stated, never hidden (MEM-018, MEM-056).
    std::vector<resource::GhostStep> drops_into(std::uint32_t target, const resource::ResourceState& state) const {
        const resource::Operation& operation = program().nodes[target].operation;
        const bool exits =
            std::holds_alternative<resource::Return>(operation) || std::holds_alternative<resource::Unwind>(operation);
        const std::optional<resource::PointerVar> assigned = assigned_pointer(operation);
        const auto dynamic = [&](resource::RegionVar region) {
            return region.value < dynamic_.size() && dynamic_[region.value];
        };
        std::vector<resource::GhostStep> steps;
        for (std::size_t index = state.guarded.size(); index-- > 0;) {
            const resource::Guarded& guarded = state.guarded[index];
            if (dynamic(guarded.provenance.region) && (exits || (assigned && guarded.pointer == *assigned))) {
                steps.emplace_back(resource::DropGuarded{static_cast<std::uint32_t>(index)});
            }
        }
        if (!exits) {
            return steps;
        }
        for (std::size_t index = state.chunks.size(); index-- > 0;) {
            if (dynamic(state.chunks[index].footprint.region)) {
                steps.emplace_back(resource::DropChunk{static_cast<std::uint32_t>(index)});
            }
        }
        for (std::size_t index = state.releases.size(); index-- > 0;) {
            if (dynamic(state.releases[index].region)) {
                steps.emplace_back(resource::DropRelease{static_cast<std::uint32_t>(index)});
            }
        }
        return steps;
    }

    // The input of a node where routes meet: the arriving chunks at the states
    // and versions the plan gives, the same release authority, the facts of
    // the objects live there only, and no context.
    std::expected<NodeState, std::string> meeting(std::uint32_t node, const NodeState& arrived) const {
        const std::vector<PlannedChunk>& planned = plan_[node];
        if (planned.size() != arrived.resources.chunks.size()) {
            return std::unexpected("the objects live at " + where(node) + " are not the chunks that arrive there");
        }
        NodeState meets;
        const auto live = [&](resource::RegionVar region) {
            return std::ranges::any_of(planned, [&](const PlannedChunk& chunk) { return chunk.region == region; });
        };
        for (const resource::Chunk& chunk : arrived.resources.chunks) {
            const auto plan = std::ranges::find_if(
                planned, [&](const PlannedChunk& entry) { return entry.region == chunk.footprint.region; });
            if (plan == planned.end()) {
                return std::unexpected("a chunk arrives at " + where(node) + " of no object live there");
            }
            resource::Chunk joined = chunk;
            joined.state = plan->state;
            joined.version = plan->version;
            meets.resources.chunks.push_back(std::move(joined));
        }
        meets.resources.releases = arrived.resources.releases;
        meets.resources.guarded = arrived.resources.guarded;
        for (const resource::Provenance& fact : arrived.resources.provenance) {
            if (live(fact.region)) {
                meets.resources.provenance.push_back(fact);
            }
        }
        for (const resource::RegionExtent& extent : arrived.resources.extents) {
            if (live(extent.region)) {
                meets.resources.extents.push_back(extent);
            }
        }
        return meets;
    }

    // The ghost steps that take `left` to `target`'s chunks: an object
    // initialized here but not on every route forgets it, and contents get
    // the version of the meeting, one step at a time.
    std::expected<std::vector<resource::GhostStep>, std::string> steps_to(const NodeState& left,
                                                                          const NodeState& target) const {
        std::vector<resource::GhostStep> steps;
        const std::size_t bound = 2 * left.resources.chunks.size() + 1;
        for (std::size_t round = 0; round <= bound; ++round) {
            auto stepped = resource::derive_edge(program(), left, steps);
            if (!stepped) {
                return std::unexpected(std::move(stepped.error()));
            }
            const auto& chunks = stepped->state.resources.chunks;
            bool changed = false;
            for (std::uint32_t index = 0; index < chunks.size() && !changed; ++index) {
                const resource::Chunk* wanted = chunk_of(target.resources, chunks[index].footprint.region);
                if (wanted == nullptr) {
                    continue;
                }
                if (chunks[index].state == resource::ObjectState::Initialized &&
                    wanted->state == resource::ObjectState::Indeterminate) {
                    steps.emplace_back(resource::Forget{index});
                    changed = true;
                } else if (chunks[index].version != wanted->version) {
                    steps.emplace_back(resource::Revise{index, wanted->version});
                    changed = true;
                }
            }
            if (!changed) {
                return steps;
            }
        }
        return std::unexpected("the chunks arriving where routes meet could not be brought to its versions");
    }

    std::expected<void, std::string> produce_node(std::uint32_t node) {
        const resource::Function& function = program();
        const std::optional<NodeState>& input = known_[node];
        if (!input) {
            return std::unexpected("no input is known for " + where(node));
        }
        resource::NodeProof proof{*input, {}, std::nullopt, std::nullopt};
        auto derived = derive(node, proof);
        if (!derived) {
            return std::unexpected(std::move(derived.error()));
        }
        auto discharges = discharge(proof.input.context, derived->owed);
        if (!discharges) {
            return std::unexpected(std::move(discharges.error()));
        }
        proof.discharges = std::move(*discharges);
        nodes_[node] = proof;
        const auto& out = function.nodes[node].edges;
        for (std::uint32_t index = 0; index < out.size(); ++index) {
            const std::uint32_t target = out[index].target;
            // What the edge gives up is dropped before anything else
            // (MEM-018, MEM-056).
            std::vector<resource::GhostStep> drops = drops_into(target, derived->edges[index].resources);
            NodeState kept = derived->edges[index];
            if (!drops.empty()) {
                auto dropped = resource::derive_edge(function, kept, drops);
                if (!dropped) {
                    return std::unexpected(std::move(dropped.error()));
                }
                kept = std::move(dropped->state);
            }
            const NodeState& left = kept;
            if (!known_[target]) {
                if (meets_[target]) {
                    auto meets = meeting(target, left);
                    if (!meets) {
                        return std::unexpected(std::move(meets.error()));
                    }
                    known_[target] = std::move(*meets);
                } else {
                    known_[target] = left;
                }
            }
            const std::optional<NodeState>& reached = known_[target];
            if (!reached) {
                return std::unexpected("no input is known for " + where(target));
            }
            resource::EdgeProof edge{node, index, false, drops, {}};
            if (meets_[target]) {
                auto steps = steps_to(left, *reached);
                if (!steps) {
                    return std::unexpected(std::move(steps.error()));
                }
                edge.steps.insert(edge.steps.end(), steps->begin(), steps->end());
            }
            auto stepped = resource::derive_edge(function, derived->edges[index], edge.steps);
            if (!stepped) {
                return std::unexpected(std::move(stepped.error()));
            }
            auto arrival = resource::arrive(stepped->state, *reached);
            if (!arrival) {
                return std::unexpected("edge " + std::to_string(index) + " of " + where(node) + ": " + arrival.error());
            }
            std::vector<kernel::Proposition> owed = std::move(stepped->owed);
            owed.insert(owed.end(), arrival->begin(), arrival->end());
            auto edge_discharges = discharge(left.context, owed);
            if (!edge_discharges) {
                return std::unexpected(std::move(edge_discharges.error()));
            }
            edge.discharges = std::move(*edge_discharges);
            edges_[node].push_back(std::move(edge));
        }
        return {};
    }

    resource::Certificate& document_;
    const kernel::Context& definitions_;
    std::size_t index_;
    std::span<const std::vector<PlannedChunk>> plan_;
    std::uint32_t first_;

    std::vector<bool> meets_;
    // The regions of dynamic storage the function acquires.
    std::vector<bool> dynamic_;
    std::vector<std::optional<NodeState>> known_;
    std::vector<resource::NodeProof> nodes_;
    std::vector<std::vector<resource::EdgeProof>> edges_;
    ProducedCertificate produced_;
};

} // namespace

std::expected<ProducedCertificate, std::string> produce_certificate(resource::Certificate& document,
                                                                    const kernel::Context& definitions,
                                                                    std::size_t function,
                                                                    std::span<const std::vector<PlannedChunk>> plan,
                                                                    std::uint32_t first_obligation) {
    if (function >= document.functions.size()) {
        return std::unexpected("the certificate holds no function " + std::to_string(function));
    }
    Producer producer(document, definitions, function, plan, first_obligation);
    return producer.run();
}

} // namespace cppl::obligations
