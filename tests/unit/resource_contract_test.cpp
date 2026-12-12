// The resource evidence contract's shapes (SPEC.md MEM-016 to MEM-022; RFC
// 0031 MSP-048): a modeled program and its certificate, as a producer builds
// them, for
//
//     void destroy_local() { int* p = new int(42); delete p; }
//
// RFC 0031 6.8's positive example. The allocation establishes the release
// authority and the scalar form; the deletion consumes both. This states the
// shapes only; whether such a certificate is accepted is the checker's to
// decide (MEM-021).

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <variant>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

kernel::Term z(kernel::Wide value) {
    return kernel::Term::literal(kernel::kMathInteger, value);
}

resource::Edge normal(std::uint32_t target) {
    return resource::Edge{resource::EdgeKind::Normal, target};
}

resource::Edge exceptional(std::uint32_t target) {
    return resource::Edge{resource::EdgeKind::Exceptional, target};
}

const resource::PointerVar kStorage{0};
const resource::PointerVar kObject{1};
const resource::RegionVar kRegion{0};

resource::Provenance designates(resource::PointerVar pointer, std::uint32_t generation) {
    return resource::Provenance{pointer, kRegion, resource::Generation{generation}, z(0), z(0), z(1), 1};
}

resource::Chunk whole(std::uint32_t generation, resource::ObjectState state, std::uint32_t version) {
    return resource::Chunk{resource::Footprint{kRegion, resource::Generation{generation}, z(0), z(1)},
                           resource::Fraction::whole(), state, resource::Version{version}};
}

// new int(42); delete p;  as storage acquisition, lifetime start, lifetime end
// and release, each its own node (MSP-017), and the allocation's exceptional
// edge to an unwind that owes nothing.
resource::Function destroy_local() {
    resource::Function function;
    function.contract.symbol = "c:@F@destroy_local#";
    function.contract.implementation = "sha256:0";
    function.pointers = 2;
    function.regions = 1;
    function.versions = 3;

    resource::Acquire acquire;
    acquire.result = kStorage;
    acquire.region = kRegion;
    acquire.storage = resource::StorageKind::Dynamic;
    acquire.form = resource::ReleaseForm::DeleteScalar;
    acquire.leaves = z(1);
    function.nodes.push_back(resource::Node{acquire, {normal(1), exceptional(5)}});
    function.nodes.push_back(resource::Node{
        resource::Begin{kObject, kStorage, 1, 1, resource::ObjectState::Initialized, resource::Version{1}},
        {normal(2)}});
    function.nodes.push_back(resource::Node{resource::End{kObject, 1, resource::Version{2}}, {normal(3)}});
    function.nodes.push_back(
        resource::Node{resource::Release{kObject, resource::ReleaseForm::DeleteScalar, {}}, {normal(4)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    function.nodes.push_back(resource::Node{resource::Unwind{}, {}});
    function.contract.exceptional = resource::Outcome{};
    return function;
}

} // namespace

// SPEC: MEM-017
CPPL_TEST(EveryOperationHasItsOwnNode) {
    const resource::Function function = destroy_local();
    CPPL_CHECK_EQ(function.nodes.size(), std::size_t{6});
    CPPL_CHECK(std::holds_alternative<resource::Acquire>(function.nodes[0].operation));
    CPPL_CHECK(std::holds_alternative<resource::Begin>(function.nodes[1].operation));
    CPPL_CHECK(std::holds_alternative<resource::End>(function.nodes[2].operation));
    CPPL_CHECK(std::holds_alternative<resource::Release>(function.nodes[3].operation));
    // A throwing allocation has both continuations (MEM-019).
    CPPL_CHECK_EQ(function.nodes[0].edges.size(), std::size_t{2});
    CPPL_CHECK((function.nodes[0].edges[1].kind == resource::EdgeKind::Exceptional));
}

// SPEC: MEM-016
CPPL_TEST(CertificateStatesEachNodesInputAndEachEdge) {
    resource::FunctionCertificate certificate;
    certificate.program = destroy_local();

    resource::ResourceState allocated;
    allocated.chunks = {whole(0, resource::ObjectState::Absent, 0)};
    allocated.releases = {resource::ReleaseToken{kRegion, resource::ReleaseForm::DeleteScalar, {}}};
    allocated.provenance = {designates(kStorage, 0)};
    allocated.extents = {resource::RegionExtent{kRegion, z(1), resource::StorageKind::Dynamic}};

    resource::ResourceState constructed = allocated;
    constructed.chunks = {whole(0, resource::ObjectState::Initialized, 1)};
    constructed.provenance.push_back(designates(kObject, 0));

    resource::ResourceState ended = constructed;
    ended.chunks = {whole(1, resource::ObjectState::Absent, 2)};

    resource::ResourceState released;
    released.provenance = constructed.provenance;
    released.extents = constructed.extents;

    certificate.nodes = {
        resource::NodeProof{resource::NodeState{{}, {}}, {}, {}, {}},
        resource::NodeProof{resource::NodeState{{}, allocated}, {}, {}, {}},
        resource::NodeProof{resource::NodeState{{}, constructed}, {}, {}, {}},
        resource::NodeProof{resource::NodeState{{}, ended}, {}, {}, {}},
        resource::NodeProof{resource::NodeState{{}, released}, {}, {}, {}},
        resource::NodeProof{resource::NodeState{{}, {}}, {}, {}, {}},
    };
    // One proof per edge, in program order.
    for (std::uint32_t node = 0; node < certificate.program.nodes.size(); ++node) {
        for (std::uint32_t edge = 0; edge < certificate.program.nodes[node].edges.size(); ++edge) {
            certificate.edges.push_back(resource::EdgeProof{node, edge, false, {}, {}});
        }
    }
    CPPL_CHECK_EQ(certificate.edges.size(), std::size_t{5});

    // The deletion consumes the authority and the chunk: nothing of the
    // region remains but the facts about it.
    CPPL_CHECK(released.chunks.empty());
    CPPL_CHECK(released.releases.empty());
    CPPL_CHECK(!resource::same_atoms(ended, released));

    resource::Certificate document;
    document.binding = resource::Binding{std::string(resource::kResourceCalculusVersion), "cppl-kernel-0.14.0",
                                         "cppl-core-0.14.0", "c++20 x86_64-linux-gnu memory-safe", "0"};
    document.functions.push_back(certificate);
    CPPL_CHECK_EQ(document.functions.size(), std::size_t{1});
}

// SPEC: MEM-018
CPPL_TEST(GhostStepsNameTheAtomsTheyConsume) {
    // Splitting [0, 4) at 2 and giving away the upper half's permission.
    const std::vector<resource::GhostStep> steps = {
        resource::SplitRange{0, z(2)},
        resource::SplitPermission{1},
        resource::DropChunk{2},
    };
    CPPL_CHECK_EQ(steps.size(), std::size_t{3});
    CPPL_CHECK(std::holds_alternative<resource::SplitRange>(steps.front()));
}

// SPEC: MEM-014
CPPL_TEST(GuardedCapabilityIsHeldUnderItsPointer) {
    // `p == nullptr || writable(p)`: nothing on entry but under p's test.
    resource::Guarded guarded;
    guarded.pointer = resource::PointerVar{0};
    guarded.provenance = designates(resource::PointerVar{0}, 0);
    guarded.chunks = {whole(0, resource::ObjectState::Indeterminate, 0)};
    resource::ResourceState entry;
    entry.guarded = {guarded};
    CPPL_CHECK(entry.chunks.empty());
    CPPL_CHECK_EQ(entry.guarded.size(), std::size_t{1});
}

// SPEC: MEM-020
CPPL_TEST(EvidenceIsNamedByPositionAndContextByIndex) {
    const std::vector<resource::Discharge> discharges = {resource::FromContext{0}, resource::FromEvidence{7}};
    CPPL_CHECK(std::holds_alternative<resource::FromContext>(discharges[0]));
    CPPL_CHECK_EQ(std::get<resource::FromEvidence>(discharges[1]).obligation, std::uint32_t{7});
    const resource::NodeState state{{kernel::Proposition::falsity()}, {}};
    CPPL_CHECK_EQ(state.context.size(), std::size_t{1});
}
