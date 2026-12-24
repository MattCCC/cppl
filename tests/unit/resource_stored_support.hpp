#pragma once

// The certificates unit_resource_stored_test and the stored-leaf mutant family
// of unit_certificate_mutation_test put to the resource checker (SPEC.md
// MEM-070, MEM-071): hand-built programs that store a pointer in a leaf, close
// the leaf over the storage it owns, and open, release and give it up again,
// in one function and across calls of a constructor- and a destructor-like
// function.
//
// The producer is the one resource_erasure_support.hpp uses, with ghost steps
// on edges and an input stated for a node where paths meet: each node's input
// is what the first edge into it leaves, or the one stated, and each
// proposition owed is met by the context where it is a member and otherwise by
// a new evidence obligation stating its closure, proven. No kernel decides
// here: a refusal these suites expect is a rule's, and what a rule leaves to
// the kernel is read from the propositions it owes.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace resource_stored {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

using resource::EdgeKind;
using resource::ObjectState;

inline const kernel::Type kZ{kernel::kMathInteger};

inline resource::Edge normal(std::uint32_t target) {
    return resource::Edge{EdgeKind::Normal, target};
}

inline resource::Edge edge(EdgeKind kind, std::uint32_t target) {
    return resource::Edge{kind, target};
}

inline resource::Footprint leaves(std::uint32_t region, std::uint32_t generation, std::uint32_t count) {
    return resource::Footprint{resource::RegionVar{region}, resource::Generation{generation}, resource::integer(0),
                               resource::integer(count)};
}

inline resource::Chunk chunk(std::uint32_t region, ObjectState state, std::uint32_t version) {
    return resource::Chunk{leaves(region, 0, 1), resource::Fraction::whole(), state, resource::Version{version}};
}

inline resource::Provenance designates(std::uint32_t pointer, std::uint32_t region) {
    return resource::Provenance{resource::PointerVar{pointer},
                                resource::RegionVar{region},
                                resource::Generation{0},
                                resource::integer(0),
                                resource::integer(0),
                                resource::integer(1),
                                1};
}

// What `int* p` of a class like `struct Box { int* p; }` owns: one int, by
// `delete`.
inline resource::Ownership one_int() {
    return resource::Ownership{1, 1, ObjectState::Initialized, resource::ReleaseForm::DeleteScalar, {}};
}

inline resource::Stored closed(std::uint32_t region, std::uint32_t version, resource::Nullness nullness) {
    return resource::Stored{chunk(region, ObjectState::Initialized, version), std::nullopt, nullness, one_int()};
}

// A function's proofs as a producer makes them: ghost steps by (node, edge),
// instantiations by node, and the input of a node where paths meet.
struct Plan {
    std::map<std::pair<std::uint32_t, std::uint32_t>, std::vector<resource::GhostStep>> steps;
    std::map<std::uint32_t, resource::Instantiation> instantiations;
    std::map<std::uint32_t, resource::NodeState> inputs;
};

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

    // The atoms a rule may take: chunks, or for a stored read the stored
    // leaves; the first one it accepts is taken.
    static std::size_t choices(const resource::Operation& operation, const resource::ResourceState& state) {
        if (std::holds_alternative<resource::ReadStored>(operation)) {
            return std::max<std::size_t>(state.stored.size(), 1);
        }
        const bool chunked =
            std::holds_alternative<resource::Begin>(operation) || std::holds_alternative<resource::Read>(operation) ||
            std::holds_alternative<resource::ReadPointer>(operation) ||
            std::holds_alternative<resource::Write>(operation) || std::holds_alternative<resource::End>(operation) ||
            std::holds_alternative<resource::Release>(operation) ||
            std::holds_alternative<resource::Launder>(operation) ||
            std::holds_alternative<resource::Offset>(operation) ||
            std::holds_alternative<resource::Member>(operation) || std::holds_alternative<resource::Store>(operation);
        return chunked ? std::max<std::size_t>(state.chunks.size(), 1) : 0;
    }

    std::optional<resource::NodeDerivation> derive(std::size_t position, std::uint32_t node,
                                                   resource::NodeProof& proof) {
        const auto& operation = certificate.functions[position].program.nodes[node].operation;
        const std::size_t tries = choices(operation, proof.input.resources);
        for (std::uint32_t taken = 0; taken < std::max<std::size_t>(tries, 1); ++taken) {
            if (tries > 0) {
                proof.chunk = taken;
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

    bool produce(const resource::Function& function, const Plan& plan = {}) {
        certificate.functions.push_back(resource::FunctionCertificate{function, {}, {}});
        const std::size_t position = certificate.functions.size() - 1;
        std::vector<std::optional<resource::NodeState>> known(function.nodes.size());
        known[0] = resource::NodeState{function.contract.preconditions, function.contract.pre};
        for (const auto& [node, state] : plan.inputs) {
            known[node] = state;
        }
        std::vector<resource::NodeProof> nodes(function.nodes.size());
        std::vector<std::vector<resource::EdgeProof>> per_node(function.nodes.size());
        std::vector<bool> done(function.nodes.size(), false);
        for (bool progress = true; progress;) {
            progress = false;
            for (std::uint32_t node = 0; node < function.nodes.size(); ++node) {
                const std::optional<resource::NodeState>& given = known[node];
                if (done[node] || !given) {
                    continue;
                }
                done[node] = true;
                progress = true;
                resource::NodeProof proof{*given, {}, std::nullopt, std::nullopt};
                if (const auto found = plan.instantiations.find(node); found != plan.instantiations.end()) {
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
                    if (const auto found = plan.steps.find({node, index}); found != plan.steps.end()) {
                        edge_proof.steps = found->second;
                    }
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
};

inline const std::string kDigest(64, 'a');

struct Document {
    kernel::Context definitions;
    resource::Certificate certificate;
    std::vector<resource::EvidenceEntry> obligations;
    std::string refusal;

    Document() {
        certificate.binding =
            resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                              std::string(kernel::kFormalCoreVersion), "c++23 x86_64", kDigest};
    }

    bool produce(const resource::Function& function, const Plan& plan) {
        Producer producer{certificate, definitions, obligations, {}};
        const bool made = producer.produce(function, plan);
        refusal = producer.refusal;
        return made;
    }

    resource::Verdict check() const {
        resource::Evidence evidence;
        evidence.digest = kDigest;
        evidence.context = &definitions;
        evidence.obligations = obligations;
        return resource::check(certificate, evidence, {});
    }

    // Refused while produced, by `rule`, where the checker's rule refuses.
    bool refused_by(std::string_view rule) const {
        if (refusal.find(rule) != std::string::npos) {
            return true;
        }
        std::cerr << "     refused otherwise: '" << refusal << "'\n";
        return false;
    }
};

inline bool checked(const resource::Verdict& verdict) {
    if (verdict.assurance == resource::Assurance::Checked) {
        return true;
    }
    std::cerr << "     not checked: " << verdict.refusal << '\n';
    return false;
}

// ---------------------------------------------------------------------------
// struct Box { int* p; };
// int owned() { int* q = new int(7); Box b; b.p = q; return *b.p ... }
// in one function: the pointer stored, the leaf closed over the int, opened
// by a read of the member, the int read, ended and deleted through the value
// read, the leaf given up and the box ended.
//
//   pointers: 0 the box's storage, 1 the int's storage, 2 the int, 3 the
//             value read from the member, 4 the box
//   regions:  0 the box (automatic), 1 the int, 2 the int reopened
//
//    0 p1 := acquire 1 leaf (new)        7 end p3
//    1 p2 := begin p1, initialized       8 release p3 (delete)
//    2 p0 := acquire 1 leaf (automatic)  9 end p4            (unhold first)
//    3 p4 := begin p0, indeterminate    10 release p0 (scope end)
//    4 store p2 into p4's leaf 0        11 return
//    5 p3 := read the stored leaf       12 unwind
//       (closed first)
//    6 x := *p3
inline constexpr std::uint32_t kOwnedRead = 5;
inline constexpr std::uint32_t kOwnedRelease = 8;

inline resource::Function owned_local() {
    resource::Function function;
    function.contract.symbol = "c:@F@owned#";
    function.contract.implementation = "sha256:owned";
    function.contract.exceptional = resource::Outcome{};
    function.logical = {kZ, kZ};
    function.pointers = 5;
    function.regions = 3;
    function.versions = 7;
    resource::Acquire heap;
    heap.result = resource::PointerVar{1};
    heap.region = resource::RegionVar{1};
    heap.storage = resource::StorageKind::Dynamic;
    heap.form = resource::ReleaseForm::DeleteScalar;
    heap.leaves = resource::integer(1);
    resource::Acquire box;
    box.result = resource::PointerVar{0};
    box.region = resource::RegionVar{0};
    box.storage = resource::StorageKind::Automatic;
    box.form = resource::ReleaseForm::ScopeEnd;
    box.leaves = resource::integer(1);
    const auto p = [](std::uint32_t value) {
        return resource::PointerVar{value};
    };
    function.nodes = {
        resource::Node{heap, {normal(1), edge(EdgeKind::Exceptional, 12)}},
        resource::Node{resource::Begin{p(2), p(1), 1, 1, ObjectState::Initialized, resource::Version{1}}, {normal(2)}},
        resource::Node{box, {normal(3)}},
        resource::Node{resource::Begin{p(4), p(0), 1, 1, ObjectState::Indeterminate, resource::Version{2}},
                       {normal(4)}},
        resource::Node{resource::Store{p(4), 0, p(2), resource::Version{3}}, {normal(5)}},
        resource::Node{resource::ReadStored{p(3), p(4), 0, resource::RegionVar{2}, resource::Version{4}}, {normal(6)}},
        resource::Node{resource::Read{resource::LogicalVar{0}, resource::LogicalVar{1}, p(3), 1, resource::Version{4}},
                       {normal(7)}},
        resource::Node{resource::End{p(3), 1, resource::Version{5}}, {normal(8)}},
        resource::Node{resource::Release{p(3), resource::ReleaseForm::DeleteScalar, {}}, {normal(9)}},
        resource::Node{resource::End{p(4), 1, resource::Version{6}}, {normal(10)}},
        resource::Node{resource::Release{p(0), resource::ReleaseForm::ScopeEnd, {}}, {normal(11)}},
        resource::Node{resource::Return{}, {}},
        resource::Node{resource::Unwind{}, {}},
    };
    return function;
}

// The leaf closed over the int's chunk and authority, both the first held,
// once stored; given up once the int is released.
inline Plan owned_local_plan() {
    Plan plan;
    plan.steps[{4, 0}] = {resource::Close{0, 0, 0, one_int()}};
    plan.steps[{kOwnedRelease, 0}] = {resource::Unhold{0}};
    return plan;
}

// ---------------------------------------------------------------------------
// Box::Box() : p(new int(7)) {}, with `this` pointer parameter 0 designating
// the box, region 0: it requires the box's leaf, indeterminate, and leaves it
// stored and closed over the int it owns; if `new` throws, it leaves the leaf
// as it found it.
//
//    0 p1 := acquire 1 leaf (new)    3 return
//    1 p2 := begin p1, initialized   4 unwind
//    2 store p2 into this's leaf 0 (closed on the way out)
inline resource::Summary make_box_contract() {
    resource::Summary contract;
    contract.symbol = "c:@S@Box@F@Box#";
    contract.implementation = "sha256:make";
    contract.pointer_parameters = 1;
    contract.regions = 1;
    contract.pre.chunks = {chunk(0, ObjectState::Indeterminate, 0)};
    contract.pre.provenance = {designates(0, 0)};
    contract.normal.state.stored = {closed(0, 1, resource::Nullness::NotNull)};
    contract.normal.state.provenance = {designates(0, 0)};
    contract.exceptional = resource::Outcome{contract.pre, {}};
    return contract;
}

inline resource::Function make_box() {
    resource::Function function;
    function.contract = make_box_contract();
    function.pointers = 3;
    function.regions = 2;
    function.versions = 3;
    resource::Acquire heap;
    heap.result = resource::PointerVar{1};
    heap.region = resource::RegionVar{1};
    heap.storage = resource::StorageKind::Dynamic;
    heap.form = resource::ReleaseForm::DeleteScalar;
    heap.leaves = resource::integer(1);
    const auto p = [](std::uint32_t value) {
        return resource::PointerVar{value};
    };
    function.nodes = {
        resource::Node{heap, {normal(1), edge(EdgeKind::Exceptional, 4)}},
        resource::Node{resource::Begin{p(2), p(1), 1, 1, ObjectState::Initialized, resource::Version{2}}, {normal(2)}},
        resource::Node{resource::Store{p(0), 0, p(2), resource::Version{1}}, {normal(3)}},
        resource::Node{resource::Return{}, {}},
        resource::Node{resource::Unwind{}, {}},
    };
    return function;
}

inline Plan make_box_plan() {
    Plan plan;
    plan.steps[{2, 0}] = {resource::Close{0, 0, 0, one_int()}};
    return plan;
}

// ---------------------------------------------------------------------------
// Box::~Box() { delete p; }: it requires the leaf closed over an int it may
// own, and leaves the leaf as an initialized leaf the caller ends.
//
//    0 p1 := read this's stored leaf    3 release p1 (delete)
//    1 test p1: not null 2, null 4      4 return (the leaf given up first)
//    2 end p1
inline resource::Summary drop_box_contract() {
    resource::Summary contract;
    contract.symbol = "c:@S@Box@F@~Box#";
    contract.implementation = "sha256:drop";
    contract.pointer_parameters = 1;
    contract.regions = 1;
    contract.pre.stored = {closed(0, 0, resource::Nullness::MaybeNull)};
    contract.pre.provenance = {designates(0, 0)};
    contract.normal.state.chunks = {chunk(0, ObjectState::Initialized, 0)};
    contract.normal.state.provenance = {designates(0, 0)};
    return contract;
}

inline resource::Function drop_box() {
    resource::Function function;
    function.contract = drop_box_contract();
    function.pointers = 2;
    function.regions = 2;
    function.versions = 3;
    const auto p = [](std::uint32_t value) {
        return resource::PointerVar{value};
    };
    function.nodes = {
        resource::Node{resource::ReadStored{p(1), p(0), 0, resource::RegionVar{1}, resource::Version{1}}, {normal(1)}},
        resource::Node{resource::TestNull{p(1)}, {edge(EdgeKind::NotNull, 2), edge(EdgeKind::Null, 4)}},
        resource::Node{resource::End{p(1), 1, resource::Version{2}}, {normal(3)}},
        resource::Node{resource::Release{p(1), resource::ReleaseForm::DeleteScalar, {}}, {normal(4)}},
        resource::Node{resource::Return{}, {}},
    };
    return function;
}

inline Plan drop_box_plan() {
    Plan plan;
    plan.steps[{1, 1}] = {resource::Unhold{0}};
    plan.steps[{3, 0}] = {resource::Unhold{0}};
    resource::NodeState meet;
    meet.resources.chunks = {chunk(0, ObjectState::Initialized, 0)};
    meet.resources.provenance = {designates(0, 0)};
    plan.inputs[4] = meet;
    return plan;
}

// ---------------------------------------------------------------------------
// void scope() { Box b; }: the box's storage, the constructor's call, the
// destructor's on the scope's end, and on the constructor's exception the
// storage given back with no destructor run ([except.ctor]).
//
//    0 p0 := acquire 1 leaf (automatic)    5 release p0 (scope end)
//    1 p1 := begin p0, indeterminate       6 return
//    2 call Box::Box(p1): normal 3,        7 end p1
//      exceptional 7                       8 release p0 (scope end)
//    3 call Box::~Box(p1) (weakened first) 9 unwind
//    4 end p1
inline constexpr std::uint32_t kScopeDestructor = 3;

inline resource::Function scope() {
    resource::Function function;
    function.contract.symbol = "c:@F@scope#";
    function.contract.implementation = "sha256:scope";
    function.contract.exceptional = resource::Outcome{};
    function.pointers = 2;
    function.regions = 1;
    function.versions = 5;
    const auto make = make_box_contract();
    const auto drop = drop_box_contract();
    function.callees = {resource::Callee{make.symbol, make.implementation},
                        resource::Callee{drop.symbol, drop.implementation}};
    resource::Acquire box;
    box.result = resource::PointerVar{0};
    box.region = resource::RegionVar{0};
    box.storage = resource::StorageKind::Automatic;
    box.form = resource::ReleaseForm::ScopeEnd;
    box.leaves = resource::integer(1);
    const auto p = [](std::uint32_t value) {
        return resource::PointerVar{value};
    };
    resource::Call construct;
    construct.callee = 0;
    construct.pointers = {p(1)};
    resource::Call destroy;
    destroy.callee = 1;
    destroy.pointers = {p(1)};
    function.nodes = {
        resource::Node{box, {normal(1)}},
        resource::Node{resource::Begin{p(1), p(0), 1, 1, ObjectState::Indeterminate, resource::Version{1}},
                       {normal(2)}},
        resource::Node{construct, {normal(3), edge(EdgeKind::Exceptional, 7)}},
        resource::Node{destroy, {normal(4)}},
        resource::Node{resource::End{p(1), 1, resource::Version{3}}, {normal(5)}},
        resource::Node{resource::Release{p(0), resource::ReleaseForm::ScopeEnd, {}}, {normal(6)}},
        resource::Node{resource::Return{}, {}},
        resource::Node{resource::End{p(1), 1, resource::Version{4}}, {normal(8)}},
        resource::Node{resource::Release{p(0), resource::ReleaseForm::ScopeEnd, {}}, {normal(9)}},
        resource::Node{resource::Unwind{}, {}},
    };
    return function;
}

inline resource::Instantiation box_at(const std::vector<std::uint32_t>& versions) {
    resource::Instantiation with;
    with.regions = {resource::RegionVar{0}};
    with.generations = {resource::Generation{0}};
    for (const auto version : versions) {
        with.versions.push_back(resource::Version{version});
    }
    return with;
}

inline Plan scope_plan() {
    Plan plan;
    plan.instantiations[2] = box_at({1, 2});
    plan.instantiations[kScopeDestructor] = box_at({2});
    plan.steps[{2, 0}] = {resource::Weaken{0}};
    return plan;
}

} // namespace resource_stored
