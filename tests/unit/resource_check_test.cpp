// The independent resource certificate checker (SPEC.md MEM-016 to MEM-022;
// RFC 0031 MSP-048, MSP-055).
//
// Each test builds a modeled program, produces its certificate the way a
// producer does -- through the rules `derive_node` states, one node after
// another -- and puts it to `check`. The positive cases are RFC 0031 6.8's
// allocation and deletion, a read whose bound the evidence proves, a
// guarded write under a null test and a call of a library model; the nearest
// negatives change one thing each and are refused by name.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"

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

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

using resource::Assurance;
using resource::EdgeKind;
using resource::ObjectState;

const kernel::Type kZ{kernel::kMathInteger};

kernel::Term var(std::uint32_t index) {
    return kernel::Term::variable(kernel::VarIndex{index});
}

resource::Edge edge(EdgeKind kind, std::uint32_t target) {
    return resource::Edge{kind, target};
}

resource::Edge normal(std::uint32_t target) {
    return edge(EdgeKind::Normal, target);
}

const std::string kDigest(64, 'a');

struct Fixture {
    kernel::Context definitions;
    resource::Evidence evidence;
    resource::Certificate certificate;
    std::vector<resource::Summary> catalog;

    Fixture() {
        evidence.digest = kDigest;
        evidence.context = &definitions;
        certificate.binding =
            resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                              std::string(kernel::kFormalCoreVersion), "c++23 x86_64", kDigest};
    }

    // A copy types against its own definitions.
    Fixture(const Fixture& other)
        : definitions(other.definitions),
          evidence(other.evidence),
          certificate(other.certificate),
          catalog(other.catalog) {
        evidence.context = &definitions;
    }
    Fixture& operator=(const Fixture&) = delete;
    Fixture(Fixture&&) = delete;
    Fixture& operator=(Fixture&&) = delete;
    ~Fixture() = default;

    resource::Verdict check() const {
        return resource::check(certificate, evidence, catalog);
    }
};

// A producer for straight programs: each node's input is what the first
// edge into it leaves, or what `inputs` states for it, and each proposition
// owed is met by the context where it is a member and otherwise by a new
// evidence obligation stating its closure, proven as `status` says. `steps`
// adds ghost steps on an edge, and `instantiations` the instantiation of a
// call. Where a rule refuses, `refusal` says why.
struct Producer {
    explicit Producer(Fixture& target) : fixture(target) {}

    Fixture& fixture;
    resource::EvidenceEntry::Status status = resource::EvidenceEntry::Status::Proven;
    std::map<std::pair<std::uint32_t, std::uint32_t>, std::vector<resource::GhostStep>> steps;
    std::map<std::uint32_t, resource::Instantiation> instantiations;
    std::map<std::uint32_t, resource::NodeState> inputs;
    std::string refusal;

    bool refused(const std::string& message) {
        refusal = message;
        return false;
    }

    bool refused_by(std::string_view rule) const {
        if (refusal.find(rule) != std::string::npos) {
            return true;
        }
        std::cerr << "     refused otherwise: " << refusal << '\n';
        return false;
    }

    std::vector<resource::Discharge> discharge(const resource::Function& function,
                                               const std::vector<kernel::Proposition>& context,
                                               const std::vector<kernel::Proposition>& owed) {
        std::vector<resource::Discharge> discharges;
        for (const auto& proposition : owed) {
            bool found = false;
            for (std::uint32_t index = 0; index < context.size(); ++index) {
                if (context[index] == proposition) {
                    discharges.emplace_back(resource::FromContext{index});
                    found = true;
                    break;
                }
            }
            if (!found) {
                discharges.emplace_back(
                    resource::FromEvidence{static_cast<std::uint32_t>(fixture.evidence.obligations.size())});
                fixture.evidence.obligations.push_back(
                    resource::EvidenceEntry{resource::closure(function, context, proposition), status, {"law"}});
            }
        }
        return discharges;
    }

    // Produces the certificate of `function` and adds it; false where a rule
    // refuses, which a test of a refusal then checks with `check` itself.
    bool produce(const resource::Function& function) {
        resource::FunctionCertificate result;
        result.program = function;
        fixture.certificate.functions.push_back(result);
        const std::size_t position = fixture.certificate.functions.size() - 1;
        std::vector<std::optional<resource::NodeState>> known(function.nodes.size());
        known[0] = resource::NodeState{function.contract.preconditions, function.contract.pre};
        for (const auto& [node, state] : inputs) {
            known[node] = state;
        }
        std::vector<resource::NodeProof> nodes(function.nodes.size());
        std::vector<resource::EdgeProof> edges;
        std::vector<std::vector<resource::EdgeProof>> per_node(function.nodes.size());
        std::vector<bool> done(function.nodes.size(), false);
        // Each node once its input is known, until none is left to do.
        for (bool progress = true; progress;) {
            progress = false;
            for (std::uint32_t node = 0; node < function.nodes.size(); ++node) {
                if (done[node] || !known[node]) {
                    continue;
                }
                done[node] = true;
                progress = true;
                if (!produce_node(function, position, node, known, nodes[node], per_node[node])) {
                    return false;
                }
            }
        }
        for (std::uint32_t node = 0; node < function.nodes.size(); ++node) {
            if (!done[node]) {
                return refused("node " + std::to_string(node) + " is reached by no edge");
            }
            for (auto& proof : per_node[node]) {
                edges.push_back(std::move(proof));
            }
        }
        fixture.certificate.functions[position].nodes = std::move(nodes);
        fixture.certificate.functions[position].edges = std::move(edges);
        return true;
    }

    bool produce_node(const resource::Function& function, std::size_t position, std::uint32_t node,
                      std::vector<std::optional<resource::NodeState>>& known, resource::NodeProof& slot,
                      std::vector<resource::EdgeProof>& edges) {
        const std::optional<resource::NodeState>& entry = known[node];
        if (!entry) {
            return false;
        }
        {
            resource::NodeProof proof{*entry, {}, std::nullopt, std::nullopt};
            if (const auto found = instantiations.find(node); found != instantiations.end()) {
                proof.instantiation = found->second;
            }
            auto derived = derive(position, node, proof);
            if (!derived) {
                return false;
            }
            proof.discharges = discharge(function, proof.input.context, derived->owed);
            slot = proof;
            for (std::uint32_t index = 0; index < function.nodes[node].edges.size(); ++index) {
                const resource::NodeState& left = derived->edges[index];
                resource::EdgeProof edge_proof{node, index, false, {}, {}};
                if (const auto found = steps.find({node, index}); found != steps.end()) {
                    edge_proof.steps = found->second;
                }
                auto stepped = resource::derive_edge(function, left, edge_proof.steps);
                if (!stepped) {
                    return refused(stepped.error());
                }
                const std::uint32_t target = function.nodes[node].edges[index].target;
                std::optional<resource::NodeState>& reached = known[target];
                if (!reached) {
                    reached = stepped->state;
                }
                auto arrival = resource::arrive(stepped->state, *reached);
                if (!arrival) {
                    return refused(arrival.error());
                }
                auto owed = stepped->owed;
                owed.insert(owed.end(), arrival->begin(), arrival->end());
                edge_proof.discharges = discharge(function, left.context, owed);
                edges.push_back(std::move(edge_proof));
            }
        }
        return true;
    }

    // The chunk a rule takes is the first one it accepts; a refusal is the
    // last one's.
    std::optional<resource::NodeDerivation> derive(std::size_t function, std::uint32_t node,
                                                   resource::NodeProof& proof) {
        const resource::Operation& operation = fixture.certificate.functions[function].program.nodes[node].operation;
        const bool chunked =
            std::holds_alternative<resource::Begin>(operation) || std::holds_alternative<resource::Read>(operation) ||
            std::holds_alternative<resource::ReadPointer>(operation) ||
            std::holds_alternative<resource::Write>(operation) || std::holds_alternative<resource::End>(operation) ||
            std::holds_alternative<resource::Release>(operation) ||
            std::holds_alternative<resource::Launder>(operation) ||
            std::holds_alternative<resource::Offset>(operation) || std::holds_alternative<resource::Member>(operation);
        if (!chunked) {
            auto derived = resource::derive_node(fixture.certificate, fixture.definitions, function, node, proof);
            if (derived) {
                return *derived;
            }
            refusal = derived.error();
            return std::nullopt;
        }
        // With no chunk held, chunk 0 is tried still, so the rule says why.
        const std::size_t held = std::max<std::size_t>(proof.input.resources.chunks.size(), 1);
        for (std::uint32_t chunk = 0; chunk < held; ++chunk) {
            proof.chunk = chunk;
            auto derived = resource::derive_node(fixture.certificate, fixture.definitions, function, node, proof);
            if (derived) {
                return *derived;
            }
            refusal = derived.error();
        }
        proof.chunk.reset();
        return std::nullopt;
    }
};

// ---------------------------------------------------------------------------
// void destroy_local() { int* p = new int(42); delete p; }  (RFC 0031 6.8)

const resource::PointerVar kStorage{0};
const resource::PointerVar kObject{1};
const resource::RegionVar kRegion{0};

resource::Function destroy_local(resource::ReleaseForm deletion = resource::ReleaseForm::DeleteScalar) {
    resource::Function function;
    function.contract.symbol = "c:@F@destroy_local#";
    function.contract.implementation = "sha256:1";
    function.contract.exceptional = resource::Outcome{};
    function.pointers = 2;
    function.regions = 1;
    function.versions = 3;
    resource::Acquire acquire;
    acquire.result = kStorage;
    acquire.region = kRegion;
    acquire.storage = resource::StorageKind::Dynamic;
    acquire.form = resource::ReleaseForm::DeleteScalar;
    acquire.leaves = resource::integer(1);
    function.nodes.push_back(resource::Node{acquire, {normal(1), edge(EdgeKind::Exceptional, 5)}});
    function.nodes.push_back(resource::Node{
        resource::Begin{kObject, kStorage, 1, 1, ObjectState::Initialized, resource::Version{1}}, {normal(2)}});
    function.nodes.push_back(resource::Node{resource::End{kObject, 1, resource::Version{2}}, {normal(3)}});
    function.nodes.push_back(resource::Node{resource::Release{kStorage, deletion, {}}, {normal(4)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    function.nodes.push_back(resource::Node{resource::Unwind{}, {}});
    return function;
}

// SPEC: MEM-012
// SPEC: MEM-017
CPPL_TEST(AllocationAndItsDeletionAreChecked) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(destroy_local()));
    const resource::Verdict verdict = fixture.check();
    CPPL_CHECK(verdict.assurance == Assurance::Checked);
    CPPL_CHECK(verdict.assumptions.empty());
    CPPL_CHECK(verdict.refusal.empty());
}

bool refused_by(const resource::Verdict& verdict, std::string_view rule) {
    if (verdict.assurance == Assurance::Rejected && verdict.refusal.find(rule) != std::string::npos) {
        return true;
    }
    std::cerr << "     refused otherwise: " << verdict.refusal << '\n';
    return false;
}

// SPEC: MEM-012
CPPL_TEST(DeletionByAnotherFormIsRefused) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(destroy_local()));
    // `delete[]` of `new int`: the certificate is the same, the program not.
    fixture.certificate.functions[0].program.nodes[3].operation =
        resource::Release{kStorage, resource::ReleaseForm::DeleteArray, {}};
    CPPL_CHECK(refused_by(fixture.check(), "MEM-012"));

    Fixture freed;
    Producer other{freed};
    CPPL_CHECK(!other.produce(destroy_local(resource::ReleaseForm::Free)));
    CPPL_CHECK(other.refused_by("MEM-012"));
}

// SPEC: MEM-012
CPPL_TEST(ReleasedStorageCannotBeReleasedAgain) {
    resource::Function function = destroy_local();
    function.nodes[3].edges = {normal(6)};
    function.nodes.push_back(
        resource::Node{resource::Release{kStorage, resource::ReleaseForm::DeleteScalar, {}}, {normal(4)}});
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(!producer.produce(function));
    CPPL_CHECK(producer.refused_by("MEM-017"));
}

// SPEC: MEM-019
CPPL_TEST(ThrowingAllocationWithoutItsExceptionalEdgeIsRefused) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(destroy_local()));
    fixture.certificate.functions[0].program.nodes[0].edges = {normal(1)};
    fixture.certificate.functions[0].edges.erase(fixture.certificate.functions[0].edges.begin() + 1);
    CPPL_CHECK(refused_by(fixture.check(), "MEM-017"));
}

// SPEC: MEM-011
// SPEC: MEM-013
CPPL_TEST(ReadAfterTheLifetimeEndsIsRefused) {
    resource::Function function = destroy_local();
    function.logical = {kZ, kZ};
    // After the end, read through the pointer the beginning formed.
    function.nodes[2].edges = {normal(6)};
    function.nodes.push_back(resource::Node{
        resource::Read{resource::LogicalVar{0}, resource::LogicalVar{1}, kObject, 1, resource::Version{2}},
        {normal(3)}});
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(!producer.produce(function));
    CPPL_CHECK(producer.refused_by("MEM-013"));
}

// ---------------------------------------------------------------------------
// int* p = new int[2]; ... delete[] p;  An empty chunk split off at the
// region's first leaf outlives its release (MEM-015, MEM-018), so a lifetime
// begins and ends over at least one leaf (MEM-011).

resource::Function array_of_two(std::vector<resource::Operation> operations) {
    resource::Function function;
    function.contract.symbol = "c:@F@array_of_two#";
    function.contract.implementation = "sha256:5";
    function.contract.exceptional = resource::Outcome{};
    function.pointers = 2;
    function.regions = 1;
    function.versions = 4;
    resource::Acquire acquire;
    acquire.result = kStorage;
    acquire.region = kRegion;
    acquire.storage = resource::StorageKind::Dynamic;
    acquire.form = resource::ReleaseForm::DeleteArray;
    acquire.leaves = resource::integer(2);
    const auto unwind = static_cast<std::uint32_t>(operations.size() + 2);
    function.nodes.push_back(resource::Node{acquire, {normal(1), edge(EdgeKind::Exceptional, unwind)}});
    for (auto& operation : operations) {
        const auto next = static_cast<std::uint32_t>(function.nodes.size() + 1);
        function.nodes.push_back(resource::Node{std::move(operation), {normal(next)}});
    }
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    function.nodes.push_back(resource::Node{resource::Unwind{}, {}});
    return function;
}

// Two splits at the first leaf: the whole chunk first, two empty ones after.
const std::vector<resource::GhostStep> kEmptyAtFirstLeaf = {resource::SplitRange{0, resource::integer(0)},
                                                            resource::SplitRange{0, resource::integer(0)}};
const std::vector<resource::GhostStep> kDropTwo = {resource::DropChunk{0}, resource::DropChunk{0}};

// SPEC: MEM-011
// SPEC: MEM-018
CPPL_TEST(ReleaseLeavingAnEmptyChunkIsChecked) {
    Fixture fixture;
    Producer producer{fixture};
    producer.steps[{2, 0}] = kEmptyAtFirstLeaf;
    producer.steps[{3, 0}] = kDropTwo;
    CPPL_CHECK(producer.produce(
        array_of_two({resource::Begin{kObject, kStorage, 2, 1, ObjectState::Initialized, resource::Version{1}},
                      resource::End{kObject, 2, resource::Version{2}},
                      resource::Release{kStorage, resource::ReleaseForm::DeleteArray, {}}})));
    const resource::Verdict verdict = fixture.check();
    CPPL_CHECK(verdict.assurance == Assurance::Checked);
    CPPL_CHECK(verdict.assumptions.empty());
    CPPL_CHECK(fixture.evidence.obligations.empty());
}

// SPEC: MEM-011
// SPEC: MEM-015
CPPL_TEST(BeginOfNoLeafInReleasedStorageIsRefused) {
    // The empty chunk left by the release would give a pointer a provenance
    // into the released block.
    Fixture fixture;
    Producer producer{fixture};
    producer.steps[{0, 0}] = kEmptyAtFirstLeaf;
    producer.steps[{2, 0}] = kDropTwo;
    CPPL_CHECK(!producer.produce(
        array_of_two({resource::Release{kStorage, resource::ReleaseForm::DeleteArray, {}},
                      resource::Begin{kObject, kStorage, 0, 1, ObjectState::Indeterminate, resource::Version{1}}})));
    CPPL_CHECK(producer.refused_by("MEM-017"));
    CPPL_CHECK(producer.refused_by("in no leaf"));
}

// SPEC: MEM-011
CPPL_TEST(EndOfNoLeafIsRefused) {
    Fixture fixture;
    Producer producer{fixture};
    producer.steps[{1, 0}] = {resource::SplitRange{0, resource::integer(0)}};
    producer.steps[{2, 0}] = {resource::DropChunk{1}};
    CPPL_CHECK(!producer.produce(
        array_of_two({resource::Begin{kObject, kStorage, 2, 1, ObjectState::Initialized, resource::Version{1}},
                      resource::End{kObject, 0, resource::Version{2}}, resource::End{kObject, 2, resource::Version{3}},
                      resource::Release{kStorage, resource::ReleaseForm::DeleteArray, {}}})));
    CPPL_CHECK(producer.refused_by("MEM-017"));
    CPPL_CHECK(producer.refused_by("ends no leaf"));
}

// The certificate of `destroy_local` with `operation` put after node `after`,
// its input the state the good certificate gives the node that followed, and
// the chunk it takes the first one held: a certificate made for the bad
// program anyway, which `check` decides.
void splice(Fixture& fixture, std::uint32_t after, const resource::Operation& operation) {
    Producer producer{fixture};
    resource::Function function = destroy_local();
    function.logical = {kZ, kZ};
    if (!producer.produce(function)) {
        return;
    }
    auto& certificate = fixture.certificate.functions[0];
    auto& program = certificate.program;
    const auto added = static_cast<std::uint32_t>(program.nodes.size());
    const std::uint32_t next = program.nodes[after].edges.front().target;
    program.nodes.push_back(resource::Node{operation, {normal(next)}});
    program.nodes[after].edges.front().target = added;
    const resource::NodeState input = certificate.nodes[next].input;
    certificate.nodes.push_back(resource::NodeProof{input, {}, std::uint32_t{0}, std::nullopt});
    certificate.edges.push_back(resource::EdgeProof{added, 0, false, {}, {}});
}

resource::Verdict spliced(std::uint32_t after, const resource::Operation& operation) {
    Fixture fixture;
    splice(fixture, after, operation);
    return fixture.check();
}

bool lapsed(const resource::Verdict& verdict, resource::Lapse::Event event, std::uint32_t node, std::uint32_t by) {
    if (verdict.assurance == Assurance::Rejected && verdict.lapse == resource::Lapse{0, node, event, by}) {
        return true;
    }
    std::cerr << "     no such lapse: " << verdict.refusal << '\n';
    return false;
}

// A refused access names the event that ended what it needed: the end of the
// objects' lifetime, or the release of their storage (RFC 0031 MSP-003). It
// is diagnostic only, so the verdict is the same without it.
// SPEC: MEM-011
// SPEC: MEM-012
// SPEC: MEM-013
CPPL_TEST(ARefusedAccessNamesTheEventThatEndedIt) {
    const resource::Read read{resource::LogicalVar{0}, resource::LogicalVar{1}, kObject, 1, resource::Version{2}};
    const resource::Write write{kObject, 1, resource::Version{0}};
    const resource::Release again{kStorage, resource::ReleaseForm::DeleteScalar, {}};
    using Event = resource::Lapse::Event;
    // After the end at node 2, and after the release at node 3.
    CPPL_CHECK(lapsed(spliced(2, read), Event::End, 6, 2));
    CPPL_CHECK(lapsed(spliced(2, write), Event::End, 6, 2));
    CPPL_CHECK(lapsed(spliced(2, resource::End{kObject, 1, resource::Version{0}}), Event::End, 6, 2));
    CPPL_CHECK(lapsed(spliced(2, resource::Offset{kObject, kObject, resource::integer(0)}), Event::End, 6, 2));
    CPPL_CHECK(lapsed(spliced(3, read), Event::Release, 6, 3));
    CPPL_CHECK(lapsed(spliced(3, again), Event::Release, 6, 3));

    // The same, as a producer finds it with the proofs made so far: the end
    // is known only once its node is proven.
    Fixture late;
    splice(late, 2, read);
    const auto& certificate = late.certificate.functions[0];
    const auto found = resource::lapse(certificate.program, certificate.nodes, 6, certificate.nodes[6].input);
    CPPL_CHECK(found == (resource::Lapse{0, 6, Event::End, 2}));
    std::vector<resource::NodeProof> partial = certificate.nodes;
    partial[2] = resource::NodeProof{};
    CPPL_CHECK(!resource::lapse(certificate.program, partial, 6, certificate.nodes[6].input).has_value());

    // An access refused for another reason names none: a read of an object
    // whose lifetime has not ended, at a version it does not hold.
    CPPL_CHECK(refused_by(spliced(1, read), "MEM-011"));
    CPPL_CHECK(!spliced(1, read).lapse.has_value());
    // Nor does an accepted certificate.
    Fixture good;
    Producer producer{good};
    CPPL_CHECK(producer.produce(destroy_local()));
    CPPL_CHECK(!good.check().lapse.has_value());
}

// The allocation and lifetime without the deletion: the return follows the
// end directly.
resource::Function leak() {
    resource::Function function = destroy_local();
    function.nodes.erase(function.nodes.begin() + 3);
    function.nodes[0].edges = {normal(1), edge(EdgeKind::Exceptional, 4)};
    function.nodes[2].edges = {normal(3)};
    return function;
}

// SPEC: MEM-018
CPPL_TEST(LeakIsExplicitAndAccepted) {
    Fixture fixture;
    Producer producer{fixture};
    producer.steps[{2, 0}] = {resource::DropChunk{0}, resource::DropRelease{0}};
    CPPL_CHECK(producer.produce(leak()));
    CPPL_CHECK(fixture.check().assurance == Assurance::Checked);

    // Without the drops the return holds what its contract does not leave.
    Fixture leaking;
    Producer silent{leaking};
    CPPL_CHECK(!silent.produce(leak()));
    CPPL_CHECK(silent.refused_by("MEM-019"));
}

// SPEC: MEM-021
CPPL_TEST(CertificateBoundToOtherEvidenceIsRefused) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(destroy_local()));
    fixture.evidence.digest = std::string(64, 'b');
    CPPL_CHECK(refused_by(fixture.check(), "MEM-021"));
    fixture.evidence.digest = kDigest;
    // Of another calculus, the version before this one among them.
    for (const char* calculus : {"cppl-resource-0.1.0", "cppl-resource-0.3.0"}) {
        fixture.certificate.binding.calculus = calculus;
        CPPL_CHECK(refused_by(fixture.check(), "MEM-021"));
    }
}

// SPEC: MEM-021
CPPL_TEST(OmittedNodesAndEdgesAreRefused) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(destroy_local()));
    CPPL_CHECK(fixture.check().assurance == Assurance::Checked);

    Fixture edgeless = fixture;
    edgeless.certificate.functions[0].edges.pop_back();
    CPPL_CHECK(refused_by(edgeless.check(), "MEM-021"));

    Fixture nodeless = fixture;
    nodeless.certificate.functions[0].nodes.pop_back();
    CPPL_CHECK(refused_by(nodeless.check(), "MEM-021"));

    Fixture reordered = fixture;
    std::swap(reordered.certificate.functions[0].edges[0], reordered.certificate.functions[0].edges[1]);
    CPPL_CHECK(refused_by(reordered.check(), "MEM-021"));

    Fixture extra = fixture;
    extra.certificate.functions[0].edges.push_back(extra.certificate.functions[0].edges.back());
    CPPL_CHECK(refused_by(extra.check(), "MEM-021"));
}

// SPEC: MEM-020
CPPL_TEST(ForgedInfeasibilityIsRefused) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(destroy_local()));
    // The allocation's exceptional edge marked infeasible, with nothing that
    // proves `false`.
    resource::EdgeProof& thrown = fixture.certificate.functions[0].edges[1];
    thrown.infeasible = true;
    thrown.discharges = {resource::FromContext{0}};
    CPPL_CHECK(refused_by(fixture.check(), "MEM-020"));
}

// ---------------------------------------------------------------------------
// int first(const int* p, int n) requires 1 <= n && readable(p, n)
//   { return *p; }
//
// Logical variables: n (parameter 0), the value read, and its saved slot.

resource::Function first(std::vector<kernel::Proposition> preconditions) {
    resource::Function function;
    function.contract.symbol = "c:@F@first#*1I#I#";
    function.contract.implementation = "sha256:2";
    function.contract.logical_parameters = {kZ};
    function.contract.pointer_parameters = 1;
    function.contract.regions = 1;
    function.contract.preconditions = std::move(preconditions);
    const resource::Chunk shared{resource::Footprint{kRegion, resource::Generation{0}, resource::integer(0), var(0)},
                                 resource::Fraction{1, 1}, ObjectState::Initialized, resource::Version{0}};
    function.contract.pre.chunks = {shared};
    function.contract.pre.provenance = {resource::Provenance{resource::PointerVar{0}, kRegion, resource::Generation{0},
                                                             resource::integer(0), resource::integer(0), var(0), 1}};
    function.contract.normal.state.chunks = {shared};
    function.logical = {kZ, kZ, kZ};
    function.pointers = 1;
    function.regions = 1;
    function.versions = 1;
    function.nodes.push_back(resource::Node{resource::Read{resource::LogicalVar{1}, resource::LogicalVar{2},
                                                           resource::PointerVar{0}, 1, resource::Version{0}},
                                            {normal(1)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

// SPEC: MEM-020
CPPL_TEST(BoundMetByTheContextIsChecked) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(first({resource::at_most(resource::integer(1), var(0))})));
    CPPL_CHECK(fixture.evidence.obligations.empty());
    CPPL_CHECK(fixture.check().assurance == Assurance::Checked);
}

// SPEC: MEM-020
CPPL_TEST(BoundMetByTheEvidenceIsChecked) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(first({resource::below(resource::integer(0), var(0))})));
    CPPL_CHECK_EQ(fixture.evidence.obligations.size(), std::size_t{2});
    CPPL_CHECK(fixture.check().assurance == Assurance::Checked);

    // The evidence's goal must be the closure under this node's context.
    Fixture other = fixture;
    other.evidence.obligations[0].goal =
        resource::closure(other.certificate.functions[0].program, {}, resource::at_most(resource::integer(1), var(0)));
    CPPL_CHECK(refused_by(other.check(), "MEM-020"));

    // An obligation the kernel did not prove meets nothing.
    Fixture unproven = fixture;
    unproven.evidence.obligations[1].status = resource::EvidenceEntry::Status::Unproven;
    CPPL_CHECK(refused_by(unproven.check(), "MEM-020"));
}

// SPEC: MEM-022
CPPL_TEST(EvidenceRelativeToATrustedLawIsConditional) {
    Fixture fixture;
    Producer producer{fixture};
    producer.status = resource::EvidenceEntry::Status::ProvenRelative;
    CPPL_CHECK(producer.produce(first({resource::below(resource::integer(0), var(0))})));
    const resource::Verdict verdict = fixture.check();
    CPPL_CHECK(verdict.assurance == Assurance::Conditional);
    CPPL_CHECK_EQ(verdict.assumptions.size(), std::size_t{1});
    CPPL_CHECK(verdict.assumptions.front().kind == resource::Assumption::Kind::RelativeEvidence);
    CPPL_CHECK_EQ(verdict.assumptions.front().name, std::string("law"));
}

// SPEC: MEM-020
CPPL_TEST(ReadPastTheArrayIsNotProvable) {
    // Nothing states n >= 1: the bound is owed and no context member meets
    // it; a certificate claiming the context does is refused.
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(first({})));
    resource::NodeProof& read = fixture.certificate.functions[0].nodes[0];
    read.discharges = {resource::FromContext{0}, resource::FromContext{0}};
    CPPL_CHECK(refused_by(fixture.check(), "MEM-020"));
}

// ---------------------------------------------------------------------------
// void clear(int* p) requires p == nullptr || writable(p)
//   { if (p != nullptr) *p = 0; }

resource::Function clear(bool tested) {
    resource::Function function;
    function.contract.symbol = "c:@F@clear#*I#";
    function.contract.implementation = "sha256:3";
    function.contract.pointer_parameters = 1;
    function.contract.regions = 1;
    const resource::Provenance designated{
        resource::PointerVar{0}, kRegion, resource::Generation{0}, resource::integer(0), resource::integer(0),
        resource::integer(1),    1};
    const resource::Chunk held{
        resource::Footprint{kRegion, resource::Generation{0}, resource::integer(0), resource::integer(1)},
        resource::Fraction::whole(), ObjectState::Indeterminate, resource::Version{0}};
    function.contract.pre.guarded = {resource::Guarded{resource::PointerVar{0}, designated, {held}, {}, {}}};
    function.pointers = 1;
    function.regions = 1;
    function.versions = 2;
    if (tested) {
        function.nodes.push_back(resource::Node{resource::TestNull{resource::PointerVar{0}},
                                                {edge(EdgeKind::NotNull, 1), edge(EdgeKind::Null, 2)}});
    } else {
        function.nodes.push_back(resource::Node{resource::Null{resource::PointerVar{0}}, {normal(1)}});
    }
    function.nodes.push_back(
        resource::Node{resource::Write{resource::PointerVar{0}, 1, resource::Version{1}}, {normal(2)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

// SPEC: MEM-014
CPPL_TEST(GuardedWriteUnderItsNullTestIsChecked) {
    Fixture fixture;
    Producer producer{fixture};
    // The written chunk is given up before the return, whose contract leaves
    // nothing, and the return starts from no fact, as both routes reach it.
    producer.steps[{1, 0}] = {resource::DropChunk{0}};
    producer.inputs[2] = resource::NodeState{};
    CPPL_CHECK(producer.produce(clear(true)));
    CPPL_CHECK(fixture.check().assurance == Assurance::Checked);
}

// SPEC: MEM-014
CPPL_TEST(GuardedWriteWithoutItsTestIsRefused) {
    // Without the test nothing opens the guarded chunk, and a write through
    // the pointer designates nothing the state holds.
    resource::Function function = clear(true);
    function.nodes[0] = resource::Node{resource::Branch{kernel::Proposition::falsity()},
                                       {edge(EdgeKind::True, 1), edge(EdgeKind::False, 2)}};
    Fixture fixture;
    Producer producer{fixture};
    producer.inputs[2] = resource::NodeState{};
    producer.steps[{0, 1}] = {resource::DropGuarded{0}};
    CPPL_CHECK(!producer.produce(function));
    CPPL_CHECK(producer.refused_by("MEM-013"));
}

// ---------------------------------------------------------------------------
// A call of a library model: void touch(int* p) requires writable(p).

resource::Summary touch(std::string implementation) {
    resource::Summary summary;
    summary.symbol = "c:@N@lib@F@touch#*I#";
    summary.implementation = std::move(implementation);
    summary.origin = resource::SummaryOrigin::Asserted;
    summary.pointer_parameters = 1;
    summary.regions = 1;
    const resource::Chunk held{
        resource::Footprint{kRegion, resource::Generation{0}, resource::integer(0), resource::integer(1)},
        resource::Fraction::whole(), ObjectState::Indeterminate, resource::Version{0}};
    summary.pre.chunks = {held};
    summary.pre.provenance = {resource::Provenance{resource::PointerVar{0}, kRegion, resource::Generation{0},
                                                   resource::integer(0), resource::integer(0), resource::integer(1),
                                                   1}};
    summary.normal.state.chunks = {held};
    summary.normal.state.chunks.front().state = ObjectState::Initialized;
    summary.normal.state.chunks.front().version = resource::Version{1};
    return summary;
}

resource::Function caller(const resource::Summary& callee) {
    resource::Function function;
    function.contract.symbol = "c:@F@caller#*I#";
    function.contract.implementation = "sha256:4";
    function.contract.pointer_parameters = 1;
    function.contract.regions = 1;
    function.contract.pre = callee.pre;
    function.contract.normal = callee.normal;
    function.pointers = 1;
    function.regions = 1;
    function.versions = 2;
    function.callees = {resource::Callee{callee.symbol, callee.implementation}};
    resource::Call call;
    call.pointers = {resource::PointerVar{0}};
    function.nodes.push_back(resource::Node{call, {normal(1)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

resource::Instantiation same_region() {
    resource::Instantiation instantiation;
    instantiation.regions = {kRegion};
    instantiation.generations = {resource::Generation{0}};
    instantiation.versions = {resource::Version{0}, resource::Version{1}};
    return instantiation;
}

// SPEC: MEM-019
// SPEC: MEM-022
CPPL_TEST(CallOfAReviewedModelIsConditionalOnIt) {
    const resource::Summary model = touch("cppl-model:touch;1;c++23;libc++");
    Fixture fixture;
    fixture.certificate.imports = {model};
    fixture.catalog = {model};
    Producer producer{fixture};
    producer.instantiations[0] = same_region();
    CPPL_CHECK(producer.produce(caller(model)));
    const resource::Verdict verdict = fixture.check();
    CPPL_CHECK(verdict.assurance == Assurance::Conditional);
    CPPL_CHECK_EQ(verdict.assumptions.size(), std::size_t{1});
    CPPL_CHECK(verdict.assumptions.front().kind == resource::Assumption::Kind::AssertedSummary);

    // A model the reviewed catalog does not hold is refused.
    Fixture unreviewed = fixture;
    unreviewed.catalog.clear();
    CPPL_CHECK(refused_by(unreviewed.check(), "MEM-019"));
}

// SPEC: MEM-019
CPPL_TEST(CallWithoutWhatTheCalleeRequiresIsRefused) {
    const resource::Summary model = touch("cppl-model:touch;1;c++23;libc++");
    resource::Function function = caller(model);
    // The caller holds only a share; the callee requires the whole.
    function.contract.pre.chunks.front().permission = resource::Fraction{1, 1};
    function.contract.normal.state.chunks.front().permission = resource::Fraction{1, 1};
    Fixture fixture;
    fixture.certificate.imports = {model};
    fixture.catalog = {model};
    Producer producer{fixture};
    producer.instantiations[0] = same_region();
    CPPL_CHECK(!producer.produce(function));
    CPPL_CHECK(producer.refused_by("MEM-019"));
}

// SPEC: MEM-019
CPPL_TEST(CallOfACalleeThatMayThrowNeedsItsExceptionalEdge) {
    resource::Summary model = touch("cppl-model:touch;1;c++23;libc++");
    model.exceptional = resource::Outcome{model.pre, {}};
    Fixture fixture;
    fixture.certificate.imports = {model};
    fixture.catalog = {model};
    Producer producer{fixture};
    producer.instantiations[0] = same_region();
    CPPL_CHECK(!producer.produce(caller(model)));
    CPPL_CHECK(producer.refused_by("MEM-019"));
}

// ---------------------------------------------------------------------------
// int next(int x) requires x < 10 { return x + 1; }  The definedness of the
// addition is a `require` of the program, owed where it stands and a member
// of the context after it (MEM-017, MEM-063). Logical variable 0 is x.

const kernel::IntType kInt32{32, kernel::Signedness::Signed};

kernel::Proposition holds(kernel::PrimOp op, kernel::Term left, kernel::Term right) {
    return kernel::Proposition::equality(kernel::Type{kernel::kBoolean},
                                         kernel::Term::primitive(op, kInt32, {std::move(left), std::move(right)}),
                                         kernel::Term::literal(kernel::kBoolean, 1));
}

kernel::Proposition below_ten() {
    return holds(kernel::PrimOp::Less, var(0), kernel::Term::literal(kInt32, 10));
}

kernel::Proposition fits() {
    return holds(kernel::PrimOp::AddFits, var(0), kernel::Term::literal(kInt32, 1));
}

resource::Function required(std::vector<kernel::Proposition> preconditions,
                            std::vector<kernel::Proposition> requirements) {
    resource::Function function;
    function.contract.symbol = "c:@F@next#I#";
    function.contract.implementation = "sha256:6";
    function.contract.logical_parameters = {kernel::Type{kInt32}};
    function.contract.preconditions = std::move(preconditions);
    function.logical = {kernel::Type{kInt32}};
    for (auto& requirement : requirements) {
        const auto next = static_cast<std::uint32_t>(function.nodes.size() + 1);
        function.nodes.push_back(resource::Node{resource::Require{std::move(requirement)}, {normal(next)}});
    }
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

// SPEC: MEM-017
// SPEC: MEM-020
CPPL_TEST(RequireIsMetByTheContextOrByEvidenceAndJoinsTheContext) {
    // The precondition meets the first; the evidence the second; the third,
    // the second's proposition again, is met by the context the second left.
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(required({below_ten()}, {below_ten(), fits(), fits()})));
    CPPL_CHECK_EQ(fixture.evidence.obligations.size(), std::size_t{1});
    const auto& nodes = fixture.certificate.functions[0].nodes;
    CPPL_CHECK(nodes[0].discharges == std::vector<resource::Discharge>{resource::FromContext{0}});
    CPPL_CHECK(nodes[1].discharges == std::vector<resource::Discharge>{resource::FromEvidence{0}});
    CPPL_CHECK(nodes[2].discharges == std::vector<resource::Discharge>{resource::FromContext{2}});
    CPPL_CHECK(fixture.check().assurance == Assurance::Checked);
}

// SPEC: MEM-020
CPPL_TEST(AnUnprovenRequireIsRefused) {
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(producer.produce(required({below_ten()}, {fits()})));
    CPPL_CHECK(fixture.check().assurance == Assurance::Checked);

    // The kernel did not prove it.
    Fixture unproven = fixture;
    unproven.evidence.obligations[0].status = resource::EvidenceEntry::Status::Unproven;
    CPPL_CHECK(refused_by(unproven.check(), "MEM-020"));

    // Its proof dropped.
    Fixture dropped = fixture;
    dropped.certificate.functions[0].nodes[0].discharges.clear();
    CPPL_CHECK(refused_by(dropped.check(), "MEM-020"));

    // A context member that is another proposition.
    Fixture other_member = fixture;
    other_member.certificate.functions[0].nodes[0].discharges = {resource::FromContext{0}};
    CPPL_CHECK(refused_by(other_member.check(), "MEM-020"));

    // Evidence whose goal is another proposition: a weaker one, and one with
    // the operands swapped.
    for (const kernel::Proposition& another :
         {holds(kernel::PrimOp::AddFits, var(0), kernel::Term::literal(kInt32, 0)),
          holds(kernel::PrimOp::AddFits, kernel::Term::literal(kInt32, 1), var(0))}) {
        Fixture forged = fixture;
        const std::vector<kernel::Proposition> context{below_ten()};
        forged.evidence.obligations[0].goal =
            resource::closure(forged.certificate.functions[0].program, context, another);
        CPPL_CHECK(refused_by(forged.check(), "MEM-020"));
    }

    // The program's requirement changed after its certificate was made: the
    // evidence is for the proposition the program no longer requires.
    Fixture changed = fixture;
    changed.certificate.functions[0].program.nodes[0].operation =
        resource::Require{holds(kernel::PrimOp::MulFits, var(0), kernel::Term::literal(kInt32, 2))};
    CPPL_CHECK(refused_by(changed.check(), "MEM-020"));

    // Without its precondition the requirement is owed under no fact, and
    // the evidence the producer cites states the closure under that context.
    Fixture bare = fixture;
    bare.certificate.functions[0].program.contract.preconditions.clear();
    CPPL_CHECK(bare.check().assurance != Assurance::Checked);
}

// SPEC: MEM-017
CPPL_TEST(ARequireLeavesByOneNormalEdgeOverTheFunctionsVariables) {
    resource::Function branching = required({}, {below_ten()});
    branching.nodes[0].edges.push_back(edge(EdgeKind::Exceptional, 1));
    Fixture fixture;
    Producer producer{fixture};
    CPPL_CHECK(!producer.produce(branching));
    CPPL_CHECK(producer.refused_by("MEM-017"));

    resource::Function foreign = required({}, {holds(kernel::PrimOp::Less, var(1), var(0))});
    Fixture other;
    Producer second{other};
    CPPL_CHECK(!second.produce(foreign));
    CPPL_CHECK(second.refused_by("variable the function does not have"));
}

} // namespace
