#include "cppl/obligations/resource_certificate.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "resource_call_steps.hpp"
#include "resource_invariants.hpp"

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

// How many times a meet gives up the members of its context a route does not
// bring before it keeps none (MEM-061).
constexpr std::size_t kMaxNarrowings = 4;

// The revisions that give each chunk of an object the plan holds as one chunk
// the version planned for it, where its state is the one planned: after a
// call, the contents a callee gave back at a version of its instantiation,
// which the lowering cannot name (MEM-019, MEM-069).
std::vector<resource::GhostStep> given_back(const resource::ResourceState& state,
                                            std::span<const PlannedChunk> planned) {
    std::vector<resource::GhostStep> steps;
    std::vector<resource::Chunk> chunks = state.chunks;
    for (std::size_t round = 0; round < state.chunks.size(); ++round) {
        const auto stale = std::ranges::find_if(chunks, [&](const resource::Chunk& chunk) {
            const auto plan = std::ranges::find_if(planned, [&](const PlannedChunk& entry) {
                return entry.region == chunk.footprint.region && !entry.leaves.has_value();
            });
            return plan != planned.end() && plan->state == chunk.state && plan->version != chunk.version;
        });
        if (stale == chunks.end()) {
            break;
        }
        const auto plan = std::ranges::find_if(
            planned, [&](const PlannedChunk& entry) { return entry.region == stale->footprint.region; });
        resource::Chunk revised = *stale;
        revised.version = plan->version;
        steps.emplace_back(resource::Revise{static_cast<std::uint32_t>(stale - chunks.begin()), plan->version});
        chunks.erase(stale);
        chunks.push_back(std::move(revised));
    }
    return steps;
}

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
             std::span<const std::vector<PlannedChunk>> plan, std::uint32_t first,
             std::optional<resource::Lapse>* lapse)
        : document_(document),
          definitions_(definitions),
          index_(function),
          plan_(plan),
          first_(first),
          lapse_(lapse) {}

    // The oracle a meet's facts are put to, and what the meets gave up
    // (MEM-061).
    void entail(const Entailment* entails) {
        entails_ = entails;
    }
    const std::vector<Unkept>& unkept() const {
        return unkept_;
    }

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
            meets_[node] = node == 0 || arrivals[node] > 1 ||
                           detail::settles_at(function, static_cast<std::uint32_t>(node)); // MEM-059
        }
        dynamic_.assign(function.regions, false);
        for (const resource::Node& node : function.nodes) {
            const auto* acquire = std::get_if<resource::Acquire>(&node.operation);
            if (acquire != nullptr && acquire->storage == resource::StorageKind::Dynamic &&
                acquire->region.value < dynamic_.size()) {
                dynamic_[acquire->region.value] = true;
            }
        }
        // A meet keeps the context every route brings; one an edge reaches
        // only after it was produced, without all of it, keeps none, and the
        // proof is made again (MEM-020). Each attempt but the last empties
        // one more meet.
        contextual_.assign(count, true);
        unbrought_.assign(count, {}); // MEM-061
        narrowed_.assign(count, 0);
        bool settled = false;
        for (std::size_t attempt = 0; attempt <= count * (kMaxNarrowings + 1) && !settled; ++attempt) {
            auto produced = produce_all();
            if (!produced) {
                return std::unexpected(std::move(produced.error()));
            }
            settled = *produced;
        }
        if (!settled) {
            return std::unexpected("the contexts where routes of function " + function.contract.symbol +
                                   " meet could not be settled");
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

    // One attempt at every node and edge: false where a meet must keep no
    // context and the attempt is to be made again.
    std::expected<bool, std::string> produce_all() {
        const resource::Function& function = program();
        const std::size_t count = function.nodes.size();
        known_.assign(count, std::nullopt);
        known_[0] = NodeState{function.contract.preconditions, function.contract.pre};
        nodes_.assign(count, resource::NodeProof{});
        started_.assign(count, false);
        edges_.assign(count, {});
        deferred_.clear();
        produced_ = ProducedCertificate{};
        restart_ = false;
        std::vector<bool> done(count, false);
        for (bool progress = true; progress && !restart_;) {
            progress = false;
            for (std::uint32_t node = 0; node < count && !restart_; ++node) {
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
        if (restart_) {
            return false;
        }
        if (!std::ranges::all_of(done, [](bool value) { return value; })) {
            return std::unexpected("a node of function " + function.contract.symbol + " is reached by no edge");
        }
        // An edge into a meet is discharged once the meet's context is
        // settled, which is when the meet is produced.
        for (Deferred& edge : deferred_) {
            const std::uint32_t target = function.nodes[edge.node].edges[edge.index].target;
            const std::optional<NodeState>& reached = known_[target];
            if (!reached) {
                return std::unexpected("no input is known for " + where(target));
            }
            auto arrival = resource::arrive(edge.stepped.state, *reached);
            if (!arrival) {
                return std::unexpected("edge " + std::to_string(edge.index) + " of " + where(edge.node) + ": " +
                                       arrival.error());
            }
            std::vector<kernel::Proposition> owed = std::move(edge.stepped.owed);
            owed.insert(owed.end(), arrival->begin(), arrival->end());
            auto discharges = discharge(edge.stepped.state.context, owed, edge.node);
            if (!discharges) {
                return std::unexpected(std::move(discharges.error()));
            }
            edges_[edge.node][edge.slot].discharges = std::move(*discharges);
        }
        return true;
    }

    std::string where(std::uint32_t node) const {
        return "node " + std::to_string(node) + " of " + program().contract.symbol;
    }

    // Each proposition owed, met by the context where it is a member and
    // otherwise cited as an evidence obligation stating its closure.
    std::expected<std::vector<resource::Discharge>, std::string> discharge(
        const std::vector<kernel::Proposition>& context, const std::vector<kernel::Proposition>& owed,
        std::uint32_t node) {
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
            produced_.owing.push_back(node);
        }
        return discharges;
    }

    // The node's rule, with the chunk it takes: the one chunk of the input the
    // rule accepts. The chunks of the region the operation's pointer
    // designates are tried last, so a refusal is the rule's for one of them;
    // with no chunk held, chunk 0 is tried still, so the rule says why.
    std::expected<resource::NodeDerivation, std::string> derive(std::uint32_t node, resource::NodeProof& proof) {
        const resource::Operation& operation = program().nodes[node].operation;
        // A call states its callee's instantiation from what the caller
        // holds (MEM-019, MEM-058).
        if (const auto* call = std::get_if<resource::Call>(&operation)) {
            auto instantiation = detail::call_instantiation(document_, program(), *call, proof.input.resources);
            if (!instantiation) {
                return std::unexpected("at " + where(node) + ": " + instantiation.error());
            }
            proof.instantiation = std::move(*instantiation);
        }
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
        // A chunk whose bounds the context settles is taken before one whose
        // bounds would be owed as evidence: an array's runs are chunks of one
        // region, and only the run holding an element bounds an access to it
        // (MEM-057). Otherwise the first chunk the rule accepts is taken.
        std::string refusal;
        std::vector<std::pair<std::uint32_t, resource::NodeDerivation>> accepted;
        for (const std::uint32_t chunk : order) {
            proof.chunk = chunk;
            auto derived = resource::derive_node(document_, definitions_, index_, node, proof);
            if (!derived) {
                refusal = std::move(derived.error());
                continue;
            }
            if (std::ranges::all_of(derived->owed, [&](const kernel::Proposition& owed) {
                    return std::ranges::find(proof.input.context, owed) != proof.input.context.end();
                })) {
                return derived;
            }
            accepted.emplace_back(chunk, std::move(*derived));
        }
        // With an oracle, of several the rule accepts, the first whose owed
        // bounds the kernel proves: a run whose bound is a term (MEM-061).
        if (entails_ != nullptr && accepted.size() > 1) {
            for (auto& [chunk, derived] : accepted) {
                if (std::ranges::all_of(derived.owed, [&](const kernel::Proposition& owed) {
                        return (*entails_)(resource::closure(program(), proof.input.context, owed));
                    })) {
                    proof.chunk = chunk;
                    return std::move(derived);
                }
            }
        }
        if (!accepted.empty()) {
            proof.chunk = accepted.front().first;
            return std::move(accepted.front().second);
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

    static void narrow(NodeState& meeting, const NodeState& arriving) {
        const auto keep = [](auto& facts, const auto& brought) {
            std::erase_if(facts, [&](const auto& fact) { return std::ranges::find(brought, fact) == brought.end(); });
        };
        keep(meeting.resources.provenance, arriving.resources.provenance);
        keep(meeting.resources.extents, arriving.resources.extents);
        keep(meeting.resources.null, arriving.resources.null);
        keep(meeting.context, arriving.context);
    }

    bool ranged(std::uint32_t node) const {
        return std::ranges::any_of(plan_[node], [](const PlannedChunk& chunk) { return chunk.leaves.has_value(); });
    }

    // The input of a node one edge reaches: what the rule leaves on it, with
    // an array's chunks brought to the runs planned there (MEM-057).
    std::expected<NodeState, std::string> shaped(std::uint32_t node, const NodeState& left) const {
        if (!ranged(node)) {
            return left;
        }
        auto steps = layout_steps(program(), left, plan_[node], entails_); // MEM-061
        if (!steps) {
            return std::unexpected("at " + where(node) + ": MEM-018: " + steps.error());
        }
        auto stepped = resource::derive_edge(program(), left, *steps);
        if (!stepped) {
            return std::unexpected("at " + where(node) + ": " + stepped.error());
        }
        return std::move(stepped->state);
    }

    // The input of a node where routes meet: the arriving chunks at the states
    // and versions the plan gives, the same release authority, the facts of
    // the objects live there only, and the arriving context, which each later
    // route narrows (`narrow`), or none where the meet keeps none.
    std::expected<NodeState, std::string> meeting(std::uint32_t node, const NodeState& arrived) const {
        const std::vector<PlannedChunk>& planned = plan_[node];
        // An array planned as runs is held as them, at the generation and
        // permission of its chunks that arrive (MEM-057).
        const auto runs = [&](resource::RegionVar region) {
            return std::ranges::any_of(
                planned, [&](const PlannedChunk& chunk) { return chunk.region == region && chunk.leaves; });
        };
        const auto whole_planned =
            std::ranges::count_if(planned, [](const PlannedChunk& chunk) { return !chunk.leaves; });
        const auto whole_arriving = std::ranges::count_if(
            arrived.resources.chunks, [&](const resource::Chunk& chunk) { return !runs(chunk.footprint.region); });
        if (whole_planned != whole_arriving) {
            return std::unexpected("the objects live at " + where(node) + " are not the chunks that arrive there");
        }
        NodeState meets;
        if (contextual_[node]) {
            meets.context = arrived.context;
            std::erase_if(meets.context, [&](const kernel::Proposition& member) { // MEM-061
                return std::ranges::find(unbrought_[node], member) != unbrought_[node].end();
            });
        }
        const auto live = [&](resource::RegionVar region) {
            return std::ranges::any_of(planned, [&](const PlannedChunk& chunk) { return chunk.region == region; });
        };
        for (const PlannedChunk& run : planned) {
            if (!run.leaves) {
                continue;
            }
            const resource::Chunk* held = chunk_of(arrived.resources, run.region);
            if (held == nullptr) {
                return std::unexpected("the objects live at " + where(node) + " are not the chunks that arrive there");
            }
            const kernel::Term lo = run.leaves->from.value_or(resource::integer(run.leaves->lo)); // MEM-061
            const kernel::Term hi = run.leaves->to.value_or(resource::integer(run.leaves->hi));
            meets.resources.chunks.push_back(
                resource::Chunk{resource::Footprint{run.region, held->footprint.generation, lo, hi}, held->permission,
                                run.state, run.version});
        }
        for (const resource::Chunk& chunk : arrived.resources.chunks) {
            if (runs(chunk.footprint.region)) {
                continue;
            }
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
                                                                          const NodeState& target,
                                                                          std::uint32_t node) const {
        // An array's chunks are brought to its planned runs first (MEM-057).
        auto laid = layout_steps(program(), left, plan_[node], entails_); // MEM-061
        if (!laid) {
            return std::unexpected("at " + where(node) + ": MEM-018: " + laid.error());
        }
        std::vector<resource::GhostStep> steps = std::move(*laid);
        const auto runs = [&](resource::RegionVar region) {
            return std::ranges::any_of(
                plan_[node], [&](const PlannedChunk& chunk) { return chunk.region == region && chunk.leaves; });
        };
        const std::size_t bound = steps.size() + 2 * left.resources.chunks.size() + 1;
        for (std::size_t round = 0; round <= bound; ++round) {
            auto stepped = resource::derive_edge(program(), left, steps);
            if (!stepped) {
                return std::unexpected(std::move(stepped.error()));
            }
            const auto& chunks = stepped->state.resources.chunks;
            bool changed = false;
            for (std::uint32_t index = 0; index < chunks.size() && !changed; ++index) {
                const resource::Chunk* wanted = chunk_of(target.resources, chunks[index].footprint.region);
                if (wanted == nullptr || runs(chunks[index].footprint.region)) {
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
        started_[node] = true;
        adopt_invariant(node); // MEM-061
        resource::NodeProof proof{*input, {}, std::nullopt, std::nullopt};
        auto derived = derive(node, proof);
        if (!derived) {
            if (lapse_ != nullptr) {
                *lapse_ = resource::lapse(function, nodes_, node, proof.input);
                if (*lapse_) {
                    (*lapse_)->function = static_cast<std::uint32_t>(index_);
                }
            }
            return std::unexpected(std::move(derived.error()));
        }
        auto discharges = discharge(proof.input.context, derived->owed, node);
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
            // Shares a callee gave back are joined, and what an exit's
            // contract does not give back is given up (MEM-059).
            const auto extend = [&](const std::vector<resource::GhostStep>& more) -> std::expected<void, std::string> {
                if (more.empty()) {
                    return {};
                }
                auto moved = resource::derive_edge(function, kept, more);
                if (!moved) {
                    return std::unexpected(std::move(moved.error()));
                }
                kept = std::move(moved->state);
                drops.insert(drops.end(), more.begin(), more.end());
                return {};
            };
            if (std::holds_alternative<resource::Call>(function.nodes[node].operation)) {
                if (auto joined = extend(detail::call_joins(function, kept, plan_[target])); !joined) {
                    return std::unexpected(std::move(joined.error()));
                }
                // What a callee gave back takes the version the lowering
                // planned for it, where the checker's rule allows (MEM-069).
                const std::vector<resource::GhostStep> revised = given_back(kept.resources, plan_[target]);
                if (!revised.empty() && resource::derive_edge(function, kept, revised)) {
                    if (auto given = extend(revised); !given) {
                        return std::unexpected(std::move(given.error()));
                    }
                }
            }
            if (auto given = extend(detail::exit_drops(function, target, plan_[target], kept.resources)); !given) {
                return std::unexpected(std::move(given.error()));
            }
            const NodeState& left = kept;
            if (!known_[target]) {
                auto entering = meets_[target] ? meeting(target, left) : shaped(target, left);
                if (!entering) {
                    return std::unexpected(std::move(entering.error()));
                }
                // What a callee takes is split off or forgotten first (MEM-059).
                if (const auto* call = std::get_if<resource::Call>(&function.nodes[target].operation)) {
                    const auto prepared = detail::call_preparation(document_, function, *call, *entering);
                    if (!prepared.empty()) {
                        auto stepped = resource::derive_edge(function, *entering, prepared);
                        if (!stepped) {
                            return std::unexpected(std::move(stepped.error()));
                        }
                        *entering = std::move(stepped->state);
                    }
                }
                known_[target] = std::move(*entering);
            }
            const std::optional<NodeState>& reached = known_[target];
            if (!reached) {
                return std::unexpected("no input is known for " + where(target));
            }
            resource::EdgeProof edge{node, index, false, drops, {}};
            if (meets_[target] || ranged(target)) {
                auto steps = steps_to(left, *reached, target);
                if (!steps) {
                    return std::unexpected(std::move(steps.error()));
                }
                edge.steps.insert(edge.steps.end(), steps->begin(), steps->end());
            }
            if (const auto* call = std::get_if<resource::Call>(&function.nodes[target].operation)) {
                auto before = resource::derive_edge(function, derived->edges[index], edge.steps);
                if (!before) {
                    return std::unexpected(std::move(before.error()));
                }
                const auto prepared = detail::call_preparation(document_, function, *call, before->state);
                edge.steps.insert(edge.steps.end(), prepared.begin(), prepared.end());
            }
            auto stepped = resource::derive_edge(function, derived->edges[index], edge.steps);
            if (!stepped) {
                return std::unexpected(std::move(stepped.error()));
            }
            // With an oracle, a route reaching a meet already produced owes
            // the facts there it does not bring, and the meet gives up those
            // it does not entail, and the proof is made again (MEM-061).
            if (entails_ != nullptr && meets_[target] && started_[target] && target != 0) {
                if (!keeps(node, target, reached->context, stepped->state)) {
                    restart_ = true;
                    return {};
                }
                auto kept_arrival = resource::arrive(stepped->state, *reached);
                if (!kept_arrival) {
                    return std::unexpected("edge " + std::to_string(index) + " of " + where(node) + ": " +
                                           kept_arrival.error());
                }
                std::vector<kernel::Proposition> owed = std::move(stepped->owed);
                owed.insert(owed.end(), kept_arrival->begin(), kept_arrival->end());
                auto kept_discharges = discharge(left.context, owed, node);
                if (!kept_discharges) {
                    return std::unexpected(std::move(kept_discharges.error()));
                }
                edge.discharges = std::move(*kept_discharges);
                edges_[node].push_back(std::move(edge));
                continue;
            }
            // Where routes meet, a fact holds only if every route brings it:
            // each route arriving before the node is produced keeps of the
            // facts there only those it brings too, such as the place of an
            // element one route alone reached (MEM-057).
            const bool settling = meets_[target] && !started_[target];
            if (std::optional<NodeState>& settled = known_[target]; settling && settled) {
                narrow(*settled, stepped->state);
            }
            // A route reaching a meet already produced, such as a loop's
            // back edge, that does not bring all of its context gives up what
            // it does not bring, a bounded number of times, and then empties
            // it, and the proof is made again (MEM-020, MEM-061): what a
            // route brings as it is, such as a contract's precondition, stays.
            if (meets_[target] && started_[target] && target != 0 && contextual_[target] &&
                !std::ranges::all_of(reached->context, [&](const kernel::Proposition& member) {
                    return std::ranges::find(stepped->state.context, member) != stepped->state.context.end();
                })) {
                if (narrowed_[target] < kMaxNarrowings) {
                    ++narrowed_[target];
                    for (const kernel::Proposition& member : reached->context) {
                        if (std::ranges::find(stepped->state.context, member) == stepped->state.context.end()) {
                            unbrought_[target].push_back(member);
                        }
                    }
                } else {
                    contextual_[target] = false;
                }
                restart_ = true;
                return {};
            }
            auto arrival = resource::arrive(stepped->state, *reached);
            if (!arrival) {
                return std::unexpected("edge " + std::to_string(index) + " of " + where(node) + ": " + arrival.error());
            }
            if (settling) {
                deferred_.push_back(Deferred{node, index, edges_[node].size(), std::move(*stepped)});
                edges_[node].push_back(std::move(edge));
                continue;
            }
            std::vector<kernel::Proposition> owed = std::move(stepped->owed);
            owed.insert(owed.end(), arrival->begin(), arrival->end());
            auto edge_discharges = discharge(left.context, owed, node);
            if (!edge_discharges) {
                return std::unexpected(std::move(edge_discharges.error()));
            }
            edge.discharges = std::move(*edge_discharges);
            edges_[node].push_back(std::move(edge));
        }
        return {};
    }

    // MEM-061: the context of meet `node`, as it is produced, gives up what
    // an earlier attempt found a route does not entail and, with an oracle,
    // takes the candidates every route that reached it entails: its loop's
    // value invariant where it is a loop's head.
    void adopt_invariant(std::uint32_t node) {
        std::optional<NodeState>& input = known_[node];
        if (!meets_[node] || node == 0 || !input) {
            return;
        }
        std::vector<kernel::Proposition>& context = input->context;
        if (node < excluded_.size()) {
            std::erase_if(context, [&](const kernel::Proposition& fact) {
                return std::ranges::find(excluded_[node], fact) != excluded_[node].end();
            });
        }
        if (entails_ == nullptr) {
            return;
        }
        const resource::Function& function = program();
        std::vector<const std::vector<kernel::Proposition>*> arrivals;
        for (const Deferred& edge : deferred_) {
            if (function.nodes[edge.node].edges[edge.index].target == node) {
                arrivals.push_back(&edge.stepped.state.context);
            }
        }
        const std::vector<resource::LogicalVar> variables = detail::meet_variables(function, plan_[node]);
        if (arrivals.empty() || variables.empty()) {
            return;
        }
        for (kernel::Proposition& candidate : detail::invariant_candidates(function, node, variables, arrivals)) {
            const bool given_up =
                node < excluded_.size() && std::ranges::find(excluded_[node], candidate) != excluded_[node].end();
            if (given_up || std::ranges::find(context, candidate) != context.end()) {
                continue;
            }
            const bool held = std::ranges::all_of(arrivals, [&](const std::vector<kernel::Proposition>* arriving) {
                return std::ranges::find(*arriving, candidate) != arriving->end() ||
                       (*entails_)(resource::closure(function, *arriving, candidate));
            });
            if (held) {
                context.push_back(std::move(candidate));
            }
        }
    }

    // Whether the route from `node` leaving `arriving` entails every fact of
    // `context`, meet `target`'s; each it does not is given up there and
    // recorded, with the route, for a refusal to name (MEM-061).
    bool keeps(std::uint32_t node, std::uint32_t target, const std::vector<kernel::Proposition>& context,
               const NodeState& arriving) {
        std::vector<kernel::Proposition> lost;
        for (const kernel::Proposition& member : context) {
            if (std::ranges::find(arriving.context, member) == arriving.context.end() &&
                !(*entails_)(resource::closure(program(), arriving.context, member))) {
                lost.push_back(member);
            }
        }
        if (lost.empty()) {
            return true;
        }
        excluded_.resize(std::max(excluded_.size(), program().nodes.size()));
        for (kernel::Proposition& fact : lost) {
            unkept_.push_back(Unkept{target, fact, node});
            excluded_[target].push_back(std::move(fact));
        }
        return false;
    }

    resource::Certificate& document_;
    const kernel::Context& definitions_;
    std::size_t index_;
    std::span<const std::vector<PlannedChunk>> plan_;
    std::uint32_t first_;
    std::optional<resource::Lapse>* lapse_;

    std::vector<bool> meets_;
    std::vector<bool> started_;
    // The regions of dynamic storage the function acquires.
    std::vector<bool> dynamic_;
    std::vector<std::optional<NodeState>> known_;
    std::vector<resource::NodeProof> nodes_;
    std::vector<std::vector<resource::EdgeProof>> edges_;
    ProducedCertificate produced_;
    // Whether each meet keeps a context, and whether this attempt found one
    // that must not (MEM-020).
    std::vector<bool> contextual_;
    // The members of each meet's context a route reaching it already
    // produced did not bring, given up, and how many times (MEM-061).
    std::vector<std::vector<kernel::Proposition>> unbrought_;
    std::vector<std::size_t> narrowed_;
    bool restart_ = false;
    // An edge into a meet not yet produced, whose discharges wait for the
    // meet's context: its node, its position among the node's edges and in
    // `edges_[node]`, and what its steps leave and owe.
    struct Deferred {
        std::uint32_t node = 0;
        std::uint32_t index = 0;
        std::size_t slot = 0;
        resource::EdgeDerivation stepped;
    };
    std::vector<Deferred> deferred_;
    // The oracle a meet's facts are put to, the facts each meet gives up,
    // and which route did not bring them (MEM-061).
    const Entailment* entails_ = nullptr;
    std::vector<std::vector<kernel::Proposition>> excluded_;
    std::vector<Unkept> unkept_;
};

} // namespace

std::expected<ProducedCertificate, std::string> produce_certificate(resource::Certificate& document,
                                                                    const kernel::Context& definitions,
                                                                    std::size_t function,
                                                                    std::span<const std::vector<PlannedChunk>> plan,
                                                                    std::uint32_t first_obligation,
                                                                    std::optional<resource::Lapse>* lapse) {
    if (function >= document.functions.size()) {
        return std::unexpected("the certificate holds no function " + std::to_string(function));
    }
    Producer producer(document, definitions, function, plan, first_obligation, lapse);
    return producer.run();
}

std::expected<ProducedCertificate, std::string> produce_certificate(
    resource::Certificate& document, const kernel::Context& definitions, std::size_t function,
    std::span<const std::vector<PlannedChunk>> plan, std::uint32_t first_obligation,
    std::optional<resource::Lapse>* lapse, const Entailment& entails) {
    if (function >= document.functions.size()) {
        return std::unexpected("the certificate holds no function " + std::to_string(function));
    }
    Producer producer(document, definitions, function, plan, first_obligation, lapse);
    producer.entail(&entails);
    auto produced = producer.run();
    if (produced) {
        produced->unkept = producer.unkept();
    }
    return produced;
}

} // namespace cppl::obligations
