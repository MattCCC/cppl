#pragma once

// The certificates unit_resource_erasure_test and the ghost mutant family of
// unit_certificate_mutation_test put to the resource checker (SPEC.md MEM-019,
// MEM-020; formal/rocq/ResourceErasure.v `op_ghost_free`).
//
// A producer for hand-built programs: each node's input is what the first
// edge into it leaves, and each proposition owed is met by the context where
// it is a member and otherwise by a new evidence obligation stating its
// closure, proven. `produce_erased` certifies a function as the same function
// with its ghost parameters made logical ones, and then gives the certificate
// the function itself: the certificate a producer would make if the ghosts had
// a value at run time, whose every proof the checker derives again but for
// the rule that ghosts have none.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace resource_erasure {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

inline const kernel::Type kZ{kernel::kMathInteger};

inline kernel::Term var(std::uint32_t index) {
    return kernel::Term::variable(kernel::VarIndex{index});
}

inline resource::Edge normal(std::uint32_t target) {
    return resource::Edge{resource::EdgeKind::Normal, target};
}

using Instantiations = std::map<std::uint32_t, resource::Instantiation>;

inline bool takes_chunk(const resource::Operation& operation) {
    return std::holds_alternative<resource::Begin>(operation) || std::holds_alternative<resource::Read>(operation) ||
           std::holds_alternative<resource::ReadPointer>(operation) ||
           std::holds_alternative<resource::Write>(operation) || std::holds_alternative<resource::End>(operation) ||
           std::holds_alternative<resource::Release>(operation) ||
           std::holds_alternative<resource::Launder>(operation) ||
           std::holds_alternative<resource::Offset>(operation) || std::holds_alternative<resource::Member>(operation);
}

struct Producer {
    resource::Certificate& certificate;
    const kernel::Context& definitions;
    std::vector<resource::EvidenceEntry>& obligations;
    std::string refusal;

    std::vector<resource::Discharge> discharge(const resource::Function& function,
                                               const std::vector<kernel::Proposition>& context,
                                               const std::vector<kernel::Proposition>& owed) {
        std::vector<resource::Discharge> discharges;
        for (const auto& proposition : owed) {
            const auto member = std::find(context.begin(), context.end(), proposition);
            if (member != context.end()) {
                discharges.emplace_back(resource::FromContext{static_cast<std::uint32_t>(member - context.begin())});
                continue;
            }
            discharges.emplace_back(resource::FromEvidence{static_cast<std::uint32_t>(obligations.size())});
            obligations.push_back(resource::EvidenceEntry{
                resource::closure(function, context, proposition), resource::EvidenceEntry::Status::Proven, {}});
        }
        return discharges;
    }

    // The chunk a rule takes is the first one it accepts.
    std::optional<resource::NodeDerivation> derive(std::size_t position, std::uint32_t node,
                                                   resource::NodeProof& proof) {
        const auto& operation = certificate.functions[position].program.nodes[node].operation;
        const bool chunked = takes_chunk(operation);
        const std::size_t tries = chunked ? std::max<std::size_t>(proof.input.resources.chunks.size(), 1) : 1;
        for (std::uint32_t chunk = 0; chunk < tries; ++chunk) {
            if (chunked) {
                proof.chunk = chunk;
            }
            auto derived = resource::derive_node(certificate, definitions, position, node, proof);
            if (derived) {
                return *derived;
            }
            refusal = derived.error();
        }
        proof.chunk.reset();
        return std::nullopt;
    }

    bool produce(const resource::Function& function, const Instantiations& instantiations = {}) {
        certificate.functions.push_back(resource::FunctionCertificate{function, {}, {}});
        const std::size_t position = certificate.functions.size() - 1;
        std::vector<std::optional<resource::NodeState>> known(function.nodes.size());
        known[0] = resource::NodeState{function.contract.preconditions, function.contract.pre};
        std::vector<resource::NodeProof> nodes(function.nodes.size());
        std::vector<std::vector<resource::EdgeProof>> per_node(function.nodes.size());
        std::vector<bool> done(function.nodes.size(), false);
        for (bool progress = true; progress;) {
            progress = false;
            for (std::uint32_t node = 0; node < function.nodes.size(); ++node) {
                const std::optional<resource::NodeState>& input = known[node];
                if (done[node] || !input) {
                    continue;
                }
                done[node] = true;
                progress = true;
                resource::NodeProof proof{*input, {}, std::nullopt, std::nullopt};
                if (const auto found = instantiations.find(node); found != instantiations.end()) {
                    proof.instantiation = found->second;
                }
                auto derived = derive(position, node, proof);
                if (!derived) {
                    return false;
                }
                proof.discharges = discharge(function, proof.input.context, derived->owed);
                nodes[node] = proof;
                for (std::uint32_t index = 0; index < function.nodes[node].edges.size(); ++index) {
                    const resource::NodeState& left = derived->edges[index];
                    resource::EdgeProof edge_proof{node, index, false, {}, {}};
                    auto stepped = resource::derive_edge(function, left, edge_proof.steps);
                    if (!stepped) {
                        refusal = stepped.error();
                        return false;
                    }
                    std::optional<resource::NodeState>& reached = known[function.nodes[node].edges[index].target];
                    if (!reached) {
                        reached = stepped->state;
                    }
                    auto arrival = resource::arrive(stepped->state, *reached);
                    if (!arrival) {
                        refusal = arrival.error();
                        return false;
                    }
                    auto owed = stepped->owed;
                    owed.insert(owed.end(), arrival->begin(), arrival->end());
                    edge_proof.discharges = discharge(function, left.context, owed);
                    per_node[node].push_back(std::move(edge_proof));
                }
            }
        }
        auto& result = certificate.functions[position];
        for (std::uint32_t node = 0; node < function.nodes.size(); ++node) {
            if (!done[node]) {
                refusal = "node " + std::to_string(node) + " is reached by no edge";
                return false;
            }
            result.edges.insert(result.edges.end(), per_node[node].begin(), per_node[node].end());
        }
        result.nodes = std::move(nodes);
        return true;
    }

    bool produce_erased(const resource::Function& function, const Instantiations& instantiations = {}) {
        resource::Function twin = function;
        auto& contract = twin.contract;
        contract.logical_parameters.insert(contract.logical_parameters.end(), contract.ghost_parameters.begin(),
                                           contract.ghost_parameters.end());
        contract.ghost_parameters.clear();
        if (!produce(twin, instantiations)) {
            return false;
        }
        certificate.functions.back().program = function;
        return true;
    }
};

// int id(int v) { return v; }, checked in the same document.
inline resource::Function identity() {
    resource::Function function;
    function.contract.symbol = "c:@F@id#I#";
    function.contract.implementation = "sha256:id";
    function.contract.logical_parameters = {kZ};
    function.contract.logical_results = {kZ};
    function.contract.normal.facts = {kernel::Proposition::equality(kZ, var(1), var(0))};
    function.logical = {kZ};
    function.nodes.push_back(resource::Node{resource::Return{{var(0)}, {}}, {}});
    return function;
}

// One logical parameter n (variable 0) and one ghost g (variable 1), which
// the precondition `n < g` mentions; every operation that evaluates a term
// evaluates one over n or a local:
//   0 a := n + 1                 4 x := id(a)
//   1 if (0 < a) else 7          5 release p
//   2 p := acquire a leaves      6 return x
//   3 q := p + a                 7 return a
inline constexpr std::uint32_t kGhost = 1;

inline resource::Function ghosted() {
    resource::Function function;
    function.contract.symbol = "c:@F@ghosted#I#";
    function.contract.implementation = "sha256:ghosted";
    function.contract.logical_parameters = {kZ};
    function.contract.ghost_parameters = {kZ};
    function.contract.logical_results = {kZ};
    function.contract.preconditions = {resource::below(var(0), var(kGhost))};
    function.logical = {kZ, kZ, kZ, kZ, kZ, kZ};
    function.pointers = 2;
    function.regions = 1;
    function.versions = 1;
    const auto identity_contract = identity().contract;
    function.callees = {resource::Callee{identity_contract.symbol, identity_contract.implementation}};
    function.nodes.push_back(
        resource::Node{resource::Assign{resource::LogicalVar{2}, resource::plus(var(0), resource::integer(1)),
                                        resource::LogicalVar{3}},
                       {normal(1)}});
    function.nodes.push_back(
        resource::Node{resource::Branch{resource::below(resource::integer(0), var(2))},
                       {resource::Edge{resource::EdgeKind::True, 2}, resource::Edge{resource::EdgeKind::False, 7}}});
    resource::Acquire acquire;
    acquire.result = resource::PointerVar{0};
    acquire.region = resource::RegionVar{0};
    acquire.leaves = var(2);
    function.nodes.push_back(resource::Node{acquire, {normal(3)}});
    function.nodes.push_back(
        resource::Node{resource::Offset{resource::PointerVar{1}, resource::PointerVar{0}, var(2)}, {normal(4)}});
    resource::Call call;
    call.logical = {var(2)};
    call.logical_results = {resource::LogicalVar{4}};
    call.saved = {resource::LogicalVar{5}};
    function.nodes.push_back(resource::Node{call, {normal(5)}});
    function.nodes.push_back(
        resource::Node{resource::Release{resource::PointerVar{0}, resource::ReleaseForm::ScopeEnd, {}}, {normal(6)}});
    function.nodes.push_back(resource::Node{resource::Return{{var(4)}, {}}, {}});
    function.nodes.push_back(resource::Node{resource::Return{{var(2)}, {}}, {}});
    return function;
}

// The call of `id` in `ghosted` instantiates nothing.
inline Instantiations ghosted_calls() {
    return {{4, resource::Instantiation{}}};
}

// int first(const int* p) requires readable(p, g) && 0 < g, with g a ghost
// (variable 0): the footprint and the provenance it holds, the precondition
// and the bounds the read and the offset owe all mention it; the offset's
// index is 0.
inline resource::Function guarded_by_ghost() {
    resource::Function function;
    function.contract.symbol = "c:@F@first#*1I#";
    function.contract.implementation = "sha256:first";
    function.contract.ghost_parameters = {kZ};
    function.contract.pointer_parameters = 1;
    function.contract.regions = 1;
    function.contract.preconditions = {resource::below(resource::integer(0), var(0))};
    const resource::Chunk shared{
        resource::Footprint{resource::RegionVar{0}, resource::Generation{0}, resource::integer(0), var(0)},
        resource::Fraction{1, 1}, resource::ObjectState::Initialized, resource::Version{0}};
    function.contract.pre.chunks = {shared};
    function.contract.pre.provenance = {resource::Provenance{resource::PointerVar{0}, resource::RegionVar{0},
                                                             resource::Generation{0}, resource::integer(0),
                                                             resource::integer(0), var(0), 1}};
    function.contract.normal.state.chunks = {shared};
    function.logical = {kZ, kZ, kZ};
    function.pointers = 2;
    function.regions = 1;
    function.versions = 1;
    function.nodes.push_back(resource::Node{
        resource::Offset{resource::PointerVar{1}, resource::PointerVar{0}, resource::integer(0)}, {normal(1)}});
    function.nodes.push_back(resource::Node{resource::Read{resource::LogicalVar{1}, resource::LogicalVar{2},
                                                           resource::PointerVar{1}, 1, resource::Version{0}},
                                            {normal(2)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

// A caller of `first` with a ghost h of its own (variable 0), which the
// call's instantiation of first's ghost is: g := h.
inline resource::Function passes_its_ghost() {
    resource::Function callee = guarded_by_ghost();
    resource::Function function;
    function.contract = callee.contract;
    function.contract.symbol = "c:@F@pass#*1I#";
    function.contract.implementation = "sha256:pass";
    function.logical = {kZ};
    function.pointers = 1;
    function.regions = 1;
    function.versions = 1;
    function.callees = {resource::Callee{callee.contract.symbol, callee.contract.implementation}};
    resource::Call call;
    call.pointers = {resource::PointerVar{0}};
    function.nodes.push_back(resource::Node{call, {normal(1)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

inline Instantiations passes_its_ghost_calls() {
    resource::Instantiation with;
    with.regions = {resource::RegionVar{0}};
    with.generations = {resource::Generation{0}};
    with.versions = {resource::Version{0}};
    with.logical = {var(0)};
    return {{0, with}};
}

} // namespace resource_erasure
