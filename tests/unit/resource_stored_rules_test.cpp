// The rules of a stored pointer, one condition at a time (SPEC.md MEM-018,
// MEM-070, MEM-071).
//
// Each case puts one node or one edge to the checker's own rule -- derive_node
// and derive_edge, the functions a certificate is derived with -- from a state
// written out here, so that what a rule accepts, what it refuses and under
// which rule, and what it leaves to the kernel as a proposition owed are each
// seen alone: a store, a stored read, the steps that close, weaken and give up
// a stored leaf, the two steps ownership rests on, forgetting a chunk and
// dropping an authority, and the shape of a stored leaf a node may start from.
// No kernel runs here: where a rule leaves a condition to it, the case reads
// the proposition the rule owes.
//
// SPEC: MEM-008, MEM-011, MEM-013, MEM-014, MEM-015, MEM-018, MEM-062, MEM-070, MEM-071

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"
#include "resource_stored_support.hpp"

#include <algorithm>
#include <cstdint>
#include <expected>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

using resource::EdgeKind;
using resource::Nullness;
using resource::ObjectState;
using resource_stored::normal;
using resource_stored::one_int;

// The region of the two-leaf element pointer 4 designates, the region of the
// dynamic int pointer 2 designates, and a region nothing mentions.
constexpr std::uint32_t kPair = 1;
constexpr std::uint32_t kBlock = 2;
constexpr std::uint32_t kFresh = 3;

resource::PointerVar p(std::uint32_t value) {
    return resource::PointerVar{value};
}

resource::RegionVar r(std::uint32_t value) {
    return resource::RegionVar{value};
}

resource::Version v(std::uint32_t value) {
    return resource::Version{value};
}

resource::Chunk leaf(std::uint32_t index, ObjectState state, std::uint32_t version) {
    return resource::Chunk{resource::Footprint{r(kPair), resource::Generation{0}, resource::integer(index),
                                               resource::integer(index + 1)},
                           resource::Fraction::whole(), state, v(version)};
}

resource::Provenance pair_of(std::uint32_t pointer) {
    return resource::Provenance{p(pointer),           r(kPair),             resource::Generation{0},
                                resource::integer(0), resource::integer(0), resource::integer(2),
                                2};
}

resource::Chunk block(ObjectState state, std::uint32_t version) {
    return resource::Chunk{resource::Footprint{r(kBlock), resource::Generation{0}, resource::integer(0),
                                               resource::integer(1)},
                           resource::Fraction::whole(), state, v(version)};
}

resource::Provenance block_of(std::uint32_t pointer) {
    return resource::Provenance{p(pointer),           r(kBlock),            resource::Generation{0},
                                resource::integer(0), resource::integer(0), resource::integer(1),
                                1};
}

resource::ReleaseToken authority(bool owned) {
    return resource::ReleaseToken{r(kBlock), resource::ReleaseForm::DeleteScalar, {}, owned};
}

resource::RegionExtent extent() {
    return resource::RegionExtent{r(kBlock), resource::integer(1), resource::StorageKind::Dynamic};
}

resource::Stored open_leaf(std::uint32_t index, std::uint32_t version, std::uint32_t opener) {
    return resource::Stored{leaf(index, ObjectState::Initialized, version), p(opener), Nullness::Null, std::nullopt};
}

resource::Stored closed_leaf(std::uint32_t index, std::uint32_t version, Nullness nullness) {
    return resource::Stored{leaf(index, ObjectState::Initialized, version), std::nullopt, nullness, one_int()};
}

// What a leaf owning one int opens to, in region kFresh at version 5.
resource::Chunk opened_chunk() {
    return resource::Chunk{resource::Footprint{r(kFresh), resource::Generation{0}, resource::integer(0),
                                               resource::integer(1)},
                           resource::Fraction::whole(), ObjectState::Initialized, v(5)};
}

resource::ReleaseToken opened_authority() {
    return resource::ReleaseToken{r(kFresh), resource::ReleaseForm::DeleteScalar, {}, true};
}

resource::Provenance opened_fact(std::uint32_t target) {
    return resource::Provenance{p(target),            r(kFresh),            resource::Generation{0},
                                resource::integer(0), resource::integer(0), resource::integer(1),
                                1};
}

resource::RegionExtent opened_extent() {
    return resource::RegionExtent{r(kFresh), resource::integer(1), resource::StorageKind::Dynamic};
}

// The element's two leaves, each its own chunk, and the pointer to it.
resource::ResourceState pair_held() {
    resource::ResourceState state;
    state.chunks = {leaf(0, ObjectState::Indeterminate, 1), leaf(1, ObjectState::Indeterminate, 1)};
    state.provenance = {pair_of(4)};
    return state;
}

// One stored leaf of the element, and the pointer to the element.
resource::ResourceState holding(resource::Stored stored) {
    resource::ResourceState state;
    state.stored = {std::move(stored)};
    state.provenance = {pair_of(4)};
    return state;
}

// The dynamic int pointer 2 designates: its chunk, authority and extent.
void add_block(resource::ResourceState& state) {
    state.chunks.push_back(block(ObjectState::Initialized, 2));
    state.releases.push_back(authority(false));
    state.provenance.push_back(block_of(2));
    state.extents.push_back(extent());
}

// A leaf open with pointer 2, and the int that pointer designates.
resource::ResourceState closable() {
    resource::ResourceState state = holding(open_leaf(1, 3, 2));
    add_block(state);
    return state;
}

// The function the rules are stated in: pointer 0 is a parameter and region 0
// the contract's; five pointer variables, four regions, versions below eight.
// Node 0 is the operation put to its rule and node 1 a return.
resource::Function rules(resource::Operation operation, std::vector<resource::Edge> edges = {normal(1)}) {
    resource::Function function;
    function.contract.symbol = "c:@F@rules#";
    function.contract.implementation = "sha256:rules";
    function.contract.pointer_parameters = 1;
    function.contract.regions = 1;
    function.pointers = 5;
    function.regions = 4;
    function.versions = 8;
    function.nodes = {resource::Node{std::move(operation), std::move(edges)}, resource::Node{resource::Return{}, {}}};
    return function;
}

using NodeResult = std::expected<resource::NodeDerivation, std::string>;
using EdgeResult = std::expected<resource::EdgeDerivation, std::string>;

// Node 0 of `function` from `input`, taking the atom `taken` names.
NodeResult node(const resource::Function& function, const resource::ResourceState& input,
                std::optional<std::uint32_t> taken) {
    resource::Certificate certificate;
    certificate.functions.push_back(resource::FunctionCertificate{function, {}, {}});
    kernel::Context definitions;
    const resource::NodeProof proof{resource::NodeState{{}, input}, {}, taken, std::nullopt};
    return resource::derive_node(certificate, definitions, 0, 0, proof);
}

// The ghost steps `stated`, applied to `from` in order.
EdgeResult steps(const resource::ResourceState& from, const std::vector<resource::GhostStep>& stated) {
    return resource::derive_edge(rules(resource::Null{p(1)}), resource::NodeState{{}, from}, stated);
}

template <typename Derived> bool accepted(const std::expected<Derived, std::string>& result) {
    if (result) {
        return true;
    }
    std::cerr << "     refused: '" << result.error() << "'\n";
    return false;
}

// Refused under `rule`, saying `what`.
template <typename Derived>
bool refused(const std::expected<Derived, std::string>& result, std::string_view rule, std::string_view what) {
    if (result) {
        std::cerr << "     accepted, where " << rule << " refuses: " << what << '\n';
        return false;
    }
    const std::string by = std::string(rule) + ": ";
    if (result.error().find(by) == std::string::npos || result.error().find(what) == std::string::npos) {
        std::cerr << "     refused otherwise: '" << result.error() << "'\n";
        return false;
    }
    return true;
}

bool owes(const std::vector<kernel::Proposition>& owed, const kernel::Proposition& proposition) {
    return std::find(owed.begin(), owed.end(), proposition) != owed.end();
}

resource::Store store_second() {
    return resource::Store{p(4), 1, p(2), v(3)};
}

resource::ReadStored read_second(std::uint32_t target = 3) {
    return resource::ReadStored{p(target), p(4), 1, r(kFresh), v(5)};
}

resource::GhostStep close(std::optional<std::uint32_t> chunk = 0, std::optional<std::uint32_t> token = 0,
                          resource::Ownership owns = one_int()) {
    return resource::Close{0, chunk, token, std::move(owns)};
}

// A store takes the chunk of the leaf it stores to and leaves that leaf held
// by a stored leaf alone, open with the pointer stored, initialized at the
// store's version. That the chunk is that leaf, and that the element lies in
// its array object, are owed.
// SPEC: MEM-013, MEM-070
CPPL_TEST(AStoreTakesTheLeafItStoresTo) {
    const auto derived = node(rules(store_second()), pair_held(), 1);
    CPPL_CHECK(accepted(derived));
    CPPL_CHECK(derived->owed.empty());
    resource::ResourceState left = pair_held();
    left.chunks = {leaf(0, ObjectState::Indeterminate, 1)};
    left.stored = {open_leaf(1, 3, 2)};
    CPPL_CHECK(derived->edges.size() == 1 && derived->edges.front().resources == left);

    // The other leaf's chunk is owed to be the leaf stored to, which it is not.
    const auto other = node(rules(store_second()), pair_held(), 0);
    CPPL_CHECK(accepted(other));
    CPPL_CHECK(owes(other->owed, resource::equal(resource::integer(0), resource::integer(1))));
    CPPL_CHECK(owes(other->owed, resource::equal(resource::integer(1), resource::integer(2))));

    // An element of two leaves in an array object of one.
    resource::ResourceState outside = pair_held();
    outside.provenance.front().object_hi = resource::integer(1);
    const auto beyond = node(rules(store_second()), outside, 1);
    CPPL_CHECK(accepted(beyond));
    CPPL_CHECK(owes(beyond->owed, resource::at_most(resource::integer(2), resource::integer(1))));
}

// SPEC: MEM-011, MEM-013, MEM-062, MEM-070
CPPL_TEST(AStoreIsRefusedWhereItsPointerChunkSourceOrVersionIsNotItsOwn) {
    const resource::ResourceState held = pair_held();
    // The pointer stored through.
    CPPL_CHECK(refused(node(rules(resource::Store{p(3), 1, p(2), v(3)}), held, 1), "MEM-013", "designates nothing"));
    CPPL_CHECK(refused(node(rules(resource::Store{p(9), 1, p(2), v(3)}), held, 1), "MEM-017", "does not have"));
    // The chunk taken: none, one of another region or generation, a share,
    // storage holding no object.
    CPPL_CHECK(refused(node(rules(store_second()), held, 2), "MEM-017", "names no chunk it holds"));
    CPPL_CHECK(refused(node(rules(store_second()), held, std::nullopt), "MEM-021", "its rule does not take"));
    resource::ResourceState elsewhere = held;
    elsewhere.chunks.push_back(block(ObjectState::Initialized, 2));
    CPPL_CHECK(refused(node(rules(store_second()), elsewhere, 2), "MEM-013", "not of the region and generation"));
    resource::ResourceState ended = held;
    ended.chunks[1].footprint.generation = resource::Generation{1};
    CPPL_CHECK(refused(node(rules(store_second()), ended, 1), "MEM-013", "not of the region and generation"));
    resource::ResourceState shared = held;
    shared.chunks[1].permission = resource::half(resource::Fraction::whole()).value();
    CPPL_CHECK(refused(node(rules(store_second()), shared, 1), "MEM-011", "held whole"));
    resource::ResourceState absent = held;
    absent.chunks[1].state = ObjectState::Absent;
    CPPL_CHECK(refused(node(rules(store_second()), absent, 1), "MEM-011", "held whole"));
    // The pointer stored, and the version the leaf gets: one of the
    // function's, held by nothing, whose contents no variable names.
    CPPL_CHECK(refused(node(rules(resource::Store{p(4), 1, p(5), v(3)}), held, 1), "MEM-017",
                       "at a version already held"));
    CPPL_CHECK(refused(node(rules(resource::Store{p(4), 1, p(2), v(8)}), held, 1), "MEM-017",
                       "at a version already held"));
    CPPL_CHECK(refused(node(rules(resource::Store{p(4), 1, p(2), v(1)}), held, 1), "MEM-017",
                       "at a version already held"));
    resource::Function named = rules(store_second());
    named.logical = {resource_stored::kZ};
    named.contents = {resource::Contents{v(3), resource::LogicalVar{0}}};
    CPPL_CHECK(refused(node(named, held, 1), "MEM-062", "no contents a variable names"));
    // The edges, and the leaf within the element.
    CPPL_CHECK(refused(node(rules(store_second(), {}), held, 1), "MEM-017", "the one normal edge"));
    CPPL_CHECK(refused(node(rules(store_second(), {resource_stored::edge(EdgeKind::Exceptional, 1)}), held, 1),
                       "MEM-017", "the one normal edge"));
    CPPL_CHECK(refused(node(rules(resource::Store{p(4), 2, p(2), v(3)}), held, 1), "MEM-017",
                       "a leaf outside the element"));
}

// A stored read gives its target the value the leaf holds: every fact of the
// pointer an open leaf is open with, null of a closed null leaf, and of a
// closed leaf that may own storage the storage itself, opened in a region
// mentioned nowhere with its authority marked owned, guarded by the target
// where the leaf may be null.
// SPEC: MEM-014, MEM-070, MEM-071
CPPL_TEST(AStoredReadGivesTheValueTheLeafHolds) {
    resource::ResourceState open = holding(open_leaf(1, 3, 2));
    add_block(open);
    const auto copied = node(rules(read_second()), open, 0);
    CPPL_CHECK(accepted(copied));
    resource::ResourceState same = open;
    same.provenance.push_back(block_of(3));
    CPPL_CHECK(copied->owed.empty() && copied->edges.front().resources == same);

    // Read into the pointer the leaf is open with: nothing changes.
    const auto itself = node(rules(read_second(2)), open, 0);
    CPPL_CHECK(accepted(itself));
    CPPL_CHECK(itself->edges.front().resources == open);

    resource::ResourceState null = holding(open_leaf(1, 3, 2));
    null.null = {p(2)};
    const auto nulled = node(rules(read_second()), null, 0);
    CPPL_CHECK(accepted(nulled));
    resource::ResourceState both = null;
    both.null.push_back(p(3));
    CPPL_CHECK(nulled->edges.front().resources == both);

    // A closed null leaf stays closed: it owns nothing to open.
    const resource::ResourceState closed_null = holding(closed_leaf(1, 3, Nullness::Null));
    const auto none = node(rules(read_second()), closed_null, 0);
    CPPL_CHECK(accepted(none));
    resource::ResourceState known = closed_null;
    known.null = {p(3)};
    CPPL_CHECK(none->edges.front().resources == known);

    const auto opened = node(rules(read_second()), holding(closed_leaf(1, 3, Nullness::NotNull)), 0);
    CPPL_CHECK(accepted(opened));
    resource::ResourceState owned = holding(open_leaf(1, 3, 3));
    owned.chunks = {opened_chunk()};
    owned.releases = {opened_authority()};
    owned.provenance.push_back(opened_fact(3));
    owned.extents = {opened_extent()};
    CPPL_CHECK(opened->edges.front().resources == owned);

    const auto guarded = node(rules(read_second()), holding(closed_leaf(1, 3, Nullness::MaybeNull)), 0);
    CPPL_CHECK(accepted(guarded));
    resource::ResourceState maybe = holding(open_leaf(1, 3, 3));
    maybe.guarded = {
        resource::Guarded{p(3), opened_fact(3), {opened_chunk()}, {opened_authority()}, {opened_extent()}}};
    CPPL_CHECK(guarded->edges.front().resources == maybe);

    // The leaf named is owed to be the leaf read.
    const auto other = node(rules(read_second()), holding(closed_leaf(0, 3, Nullness::Null)), 0);
    CPPL_CHECK(accepted(other));
    CPPL_CHECK(owes(other->owed, resource::equal(resource::integer(0), resource::integer(1))));
}

// SPEC: MEM-008, MEM-013, MEM-014, MEM-070, MEM-071
CPPL_TEST(AStoredReadIsRefusedWhereItsLeafTargetRegionOrVersionIsNotItsOwn) {
    const resource::ResourceState held = holding(closed_leaf(1, 3, Nullness::NotNull));
    // The pointer read through, and the leaf named.
    CPPL_CHECK(refused(node(rules(resource::ReadStored{p(3), p(2), 1, r(kFresh), v(5)}), held, 0), "MEM-013",
                       "designates nothing"));
    CPPL_CHECK(refused(node(rules(read_second()), held, 1), "MEM-070", "names no stored leaf it holds"));
    resource::ResourceState elsewhere = held;
    elsewhere.stored.front().holder = block(ObjectState::Initialized, 3);
    CPPL_CHECK(refused(node(rules(read_second()), elsewhere, 0), "MEM-013",
                       "the stored leaf named is not of the region"));
    // The target, the edges and the leaf within the element.
    CPPL_CHECK(refused(node(rules(read_second(0)), held, 0), "MEM-017", "reads a pointer into a parameter"));
    CPPL_CHECK(refused(node(rules(read_second(5)), held, 0), "MEM-017", "reads a pointer into a parameter"));
    CPPL_CHECK(refused(node(rules(read_second(), {}), held, 0), "MEM-017", "the one normal edge"));
    CPPL_CHECK(refused(node(rules(resource::ReadStored{p(3), p(4), 2, r(kFresh), v(5)}), held, 0), "MEM-017",
                       "a leaf outside the element"));
    // A target that guards resources, or that another leaf is open with,
    // keeps its value.
    resource::ResourceState guarding = holding(closed_leaf(1, 3, Nullness::Null));
    guarding.guarded = {resource::Guarded{p(3), block_of(3), {}, {}, {}}};
    CPPL_CHECK(refused(node(rules(read_second()), guarding, 0), "MEM-014", "guarded by it"));
    resource::ResourceState opening = holding(closed_leaf(1, 3, Nullness::Null));
    opening.stored.push_back(open_leaf(0, 4, 3));
    CPPL_CHECK(refused(node(rules(read_second()), opening, 0), "MEM-071", "a stored leaf open with it"));
    opening.stored.front() = open_leaf(1, 3, 2);
    CPPL_CHECK(refused(node(rules(read_second()), opening, 0), "MEM-071", "a stored leaf open with it"));
    // The region owned storage opens in: not the contract's, not one the
    // state mentions, not one the function does not have.
    for (const std::uint32_t region : {0U, kPair, 4U}) {
        CPPL_CHECK(refused(node(rules(resource::ReadStored{p(3), p(4), 1, r(region), v(5)}), held, 0), "MEM-008",
                           "already mentioned"));
    }
    // Its version: not one held, not one the function does not have, not one
    // an operation establishes, not one whose contents a variable names.
    for (const std::uint32_t version : {3U, 8U}) {
        CPPL_CHECK(refused(node(rules(resource::ReadStored{p(3), p(4), 1, r(kFresh), v(version)}), held, 0),
                           "MEM-071", "already held, established or named"));
    }
    resource::Function established = rules(read_second());
    established.nodes.push_back(resource::Node{resource::Write{p(4), 1, v(5)}, {normal(1)}});
    CPPL_CHECK(refused(node(established, held, 0), "MEM-071", "already held, established or named"));
    resource::Function named = rules(read_second());
    named.logical = {resource_stored::kZ};
    named.contents = {resource::Contents{v(5), resource::LogicalVar{0}}};
    CPPL_CHECK(refused(node(named, held, 0), "MEM-071", "already held, established or named"));
}

// A leaf closes over the whole dynamic block its pointer designates the start
// of, taking the block's chunk and authority and every fact of its region, or
// over nothing where its pointer is null.
// SPEC: MEM-071
CPPL_TEST(ALeafClosesOverTheWholeBlockItsPointerDesignates) {
    const auto closed = steps(closable(), {close()});
    CPPL_CHECK(accepted(closed));
    CPPL_CHECK(closed->owed.empty());
    CPPL_CHECK(closed->state.resources == holding(closed_leaf(1, 3, Nullness::NotNull)));

    // Every other name of the block goes with it.
    resource::ResourceState aliased = closable();
    aliased.provenance.push_back(block_of(1));
    const auto alone = steps(aliased, {close()});
    CPPL_CHECK(accepted(alone));
    CPPL_CHECK(alone->state.resources == holding(closed_leaf(1, 3, Nullness::NotNull)));

    resource::ResourceState null = holding(open_leaf(1, 3, 2));
    null.null = {p(2)};
    const auto nothing = steps(null, {close(std::nullopt, std::nullopt)});
    CPPL_CHECK(accepted(nothing));
    resource::ResourceState owning_nothing = holding(closed_leaf(1, 3, Nullness::Null));
    owning_nothing.null = {p(2)};
    CPPL_CHECK(nothing->state.resources == owning_nothing);

    // Initialized storage is owned as indeterminate storage as well.
    resource::Ownership indeterminate = one_int();
    indeterminate.state = ObjectState::Indeterminate;
    const auto weaker = steps(closable(), {close(0, 0, indeterminate)});
    CPPL_CHECK(accepted(weaker));
    CPPL_CHECK(weaker->state.resources.stored.front().owns == indeterminate);

    // The second leaf of a block of two is not the start of a block of one:
    // the offset, the array object, the chunk and the extent are each owed.
    resource::ResourceState wide = holding(open_leaf(1, 3, 2));
    wide.chunks = {resource::Chunk{
        resource::Footprint{r(kBlock), resource::Generation{0}, resource::integer(0), resource::integer(2)},
        resource::Fraction::whole(), ObjectState::Initialized, v(2)}};
    wide.releases = {authority(false)};
    wide.provenance.push_back(resource::Provenance{p(2), r(kBlock), resource::Generation{0}, resource::integer(1),
                                                   resource::integer(0), resource::integer(2), 1});
    wide.extents = {resource::RegionExtent{r(kBlock), resource::integer(2), resource::StorageKind::Dynamic}};
    const auto partly = steps(wide, {close()});
    CPPL_CHECK(accepted(partly));
    CPPL_CHECK(owes(partly->owed, resource::equal(resource::integer(1), resource::integer(0))));
    CPPL_CHECK(std::count(partly->owed.begin(), partly->owed.end(),
                          resource::equal(resource::integer(2), resource::integer(1))) == 3);
}

// SPEC: MEM-013, MEM-071
CPPL_TEST(ACloseIsRefusedWhereTheLeafDoesNotHoldWhatItWouldOwn) {
    const resource::ResourceState held = closable();
    // The leaf: one held, and open.
    CPPL_CHECK(refused(steps(held, {resource::Close{1, 0, 0, one_int()}}), "MEM-071", "closes no stored leaf"));
    CPPL_CHECK(refused(steps(held, {close(), close()}), "MEM-071", "closes no stored leaf"));
    // What it would own: whole live elements, by a dynamic form.
    std::vector<resource::Ownership> malformed(8, one_int());
    malformed[0].leaves = 0;
    malformed[1].stride = 0;
    malformed[2].leaves = 3;
    malformed[2].stride = 2;
    malformed[3].state = ObjectState::Absent;
    malformed[4].form = resource::ReleaseForm::ScopeEnd;
    malformed[5].form = resource::ReleaseForm::Unspecified;
    malformed[6].form = resource::ReleaseForm::Custom;
    malformed[7].deallocator = "drop";
    for (const auto& owns : malformed) {
        CPPL_CHECK(refused(steps(held, {close(0, 0, owns)}), "MEM-071", "whole live elements"));
    }
    // The pointer it is open with: tested for null, and null or known.
    resource::ResourceState untested = holding(open_leaf(1, 3, 2));
    untested.guarded = {resource::Guarded{p(2), block_of(2), {block(ObjectState::Initialized, 2)},
                                          {authority(false)}, {extent()}}};
    CPPL_CHECK(refused(steps(untested, {close(std::nullopt, std::nullopt)}), "MEM-071", "tested for null"));
    resource::ResourceState null = held;
    null.null = {p(2)};
    CPPL_CHECK(refused(steps(null, {close()}), "MEM-071", "a stored null pointer owns nothing"));
    CPPL_CHECK(refused(steps(null, {close(0, std::nullopt)}), "MEM-071", "a stored null pointer owns nothing"));
    CPPL_CHECK(refused(steps(holding(open_leaf(1, 3, 2)), {close()}), "MEM-013", "knows nothing of"));
    // The chunk and the authority: named, and held.
    CPPL_CHECK(refused(steps(held, {close(std::nullopt, 0)}), "MEM-071", "over no chunk or no authority"));
    CPPL_CHECK(refused(steps(held, {close(0, std::nullopt)}), "MEM-071", "over no chunk or no authority"));
    CPPL_CHECK(refused(steps(held, {close(1, 0)}), "MEM-071", "over no chunk or no authority"));
    CPPL_CHECK(refused(steps(held, {close(0, 1)}), "MEM-071", "over no chunk or no authority"));
    // The chunk: of the block's region and generation, whole, live, in the
    // state owned at least.
    resource::ResourceState other = held;
    other.chunks.push_back(leaf(0, ObjectState::Initialized, 4));
    CPPL_CHECK(refused(steps(other, {close(1, 0)}), "MEM-071", "not the whole storage"));
    resource::ResourceState shared = held;
    shared.chunks.front().permission = resource::half(resource::Fraction::whole()).value();
    CPPL_CHECK(refused(steps(shared, {close()}), "MEM-071", "not the whole storage"));
    resource::ResourceState absent = held;
    absent.chunks.front().state = ObjectState::Absent;
    CPPL_CHECK(refused(steps(absent, {close()}), "MEM-071", "not the whole storage"));
    resource::ResourceState stale = held;
    stale.chunks.front().footprint.generation = resource::Generation{1};
    CPPL_CHECK(refused(steps(stale, {close()}), "MEM-071", "not the whole storage"));
    resource::ResourceState raw = held;
    raw.chunks.front().state = ObjectState::Indeterminate;
    CPPL_CHECK(refused(steps(raw, {close()}), "MEM-071", "not the whole storage"));
    // The authority: of the block's region, by the form and deallocator
    // owned, and elements of the stride owned.
    resource::ResourceState foreign = held;
    foreign.releases.front().region = r(kPair);
    CPPL_CHECK(refused(steps(foreign, {close()}), "MEM-071", "not of the region, form and deallocator"));
    resource::Ownership array = one_int();
    array.form = resource::ReleaseForm::DeleteArray;
    CPPL_CHECK(refused(steps(held, {close(0, 0, array)}), "MEM-071", "not of the region, form and deallocator"));
    resource::Ownership custom = one_int();
    custom.form = resource::ReleaseForm::Custom;
    custom.deallocator = "drop";
    CPPL_CHECK(refused(steps(held, {close(0, 0, custom)}), "MEM-071", "not of the region, form and deallocator"));
    resource::Ownership strided = one_int();
    strided.leaves = 2;
    strided.stride = 2;
    CPPL_CHECK(refused(steps(held, {close(0, 0, strided)}), "MEM-071", "not of the region, form and deallocator"));
    // The extent: known, and dynamic.
    resource::ResourceState unknown = held;
    unknown.extents.clear();
    CPPL_CHECK(refused(steps(unknown, {close()}), "MEM-071", "dynamic storage of a known extent"));
    resource::ResourceState automatic = held;
    automatic.extents.front().storage = resource::StorageKind::Automatic;
    CPPL_CHECK(refused(steps(automatic, {close()}), "MEM-071", "dynamic storage of a known extent"));
    // Nothing else holds or names the block once it is owned.
    resource::ResourceState split = held;
    split.chunks.push_back(resource::Chunk{
        resource::Footprint{r(kBlock), resource::Generation{0}, resource::integer(1), resource::integer(2)},
        resource::Fraction::whole(), ObjectState::Initialized, v(4)});
    CPPL_CHECK(refused(steps(split, {close()}), "MEM-071", "still held or named elsewhere"));
    resource::ResourceState promised = held;
    promised.guarded = {resource::Guarded{p(1), block_of(1), {}, {}, {}}};
    CPPL_CHECK(refused(steps(promised, {close()}), "MEM-071", "still held or named elsewhere"));
}

// SPEC: MEM-071
CPPL_TEST(ALeafIsWeakenedOnlyClosedAndOnce) {
    for (const Nullness known : {Nullness::NotNull, Nullness::Null}) {
        const auto weakened = steps(holding(closed_leaf(1, 3, known)), {resource::Weaken{0}});
        CPPL_CHECK(accepted(weakened));
        CPPL_CHECK(weakened->owed.empty());
        CPPL_CHECK(weakened->state.resources == holding(closed_leaf(1, 3, Nullness::MaybeNull)));
    }
    CPPL_CHECK(refused(steps(holding(closed_leaf(1, 3, Nullness::MaybeNull)), {resource::Weaken{0}}), "MEM-071",
                       "weakens no closed stored leaf"));
    CPPL_CHECK(refused(steps(holding(open_leaf(1, 3, 2)), {resource::Weaken{0}}), "MEM-071",
                       "weakens no closed stored leaf"));
    CPPL_CHECK(refused(steps(holding(closed_leaf(1, 3, Nullness::NotNull)), {resource::Weaken{1}}), "MEM-071",
                       "weakens no closed stored leaf"));
}

// A leaf is given up for its holder chunk, whole and initialized at the
// store's version, where it is open or closed null, and never while it owns
// or may own storage.
// SPEC: MEM-071
CPPL_TEST(ALeafIsGivenUpOnlyWhereItOwnsNothing) {
    resource::ResourceState back;
    back.chunks = {leaf(1, ObjectState::Initialized, 3)};
    back.provenance = {pair_of(4)};
    const auto open = steps(holding(open_leaf(1, 3, 2)), {resource::Unhold{0}});
    CPPL_CHECK(accepted(open));
    CPPL_CHECK(open->owed.empty() && open->state.resources == back);
    const auto null = steps(holding(closed_leaf(1, 3, Nullness::Null)), {resource::Unhold{0}});
    CPPL_CHECK(accepted(null));
    CPPL_CHECK(null->state.resources == back);
    for (const Nullness owning : {Nullness::NotNull, Nullness::MaybeNull}) {
        CPPL_CHECK(refused(steps(holding(closed_leaf(1, 3, owning)), {resource::Unhold{0}}), "MEM-071",
                           "may own storage"));
    }
    CPPL_CHECK(refused(steps(holding(open_leaf(1, 3, 2)), {resource::Unhold{1}}), "MEM-071",
                       "gives up no stored leaf"));
}

// A leaf is given up only at a version whose contents no variable names: its
// holder comes back an initialized chunk at that version, and what it holds
// is the pointer stored. No rule gives a holder such a version, so only a node
// no edge reaches can start from one, and the certificate stating it there is
// refused all the same, as the model's executable check refuses it: the two
// give one verdict on every certificate.
// SPEC: MEM-062, MEM-071
CPPL_TEST(ALeafIsGivenUpOnlyAtAVersionNoVariableNames) {
    // The step alone, in a function that names the contents of version 3.
    const std::vector<resource::GhostStep> give{resource::Unhold{0}};
    resource::Function named = rules(resource::Null{p(1)});
    named.logical = {resource_stored::kZ};
    named.contents = {resource::Contents{v(3), resource::LogicalVar{0}}};
    for (const resource::Stored& stored : {open_leaf(1, 3, 2), closed_leaf(1, 3, Nullness::Null)}) {
        CPPL_CHECK(refused(resource::derive_edge(named, resource::NodeState{{}, holding(stored)}, give), "MEM-062",
                           "whose contents no variable names"));
    }
    named.contents = {resource::Contents{v(4), resource::LogicalVar{0}}};
    CPPL_CHECK(accepted(resource::derive_edge(named, resource::NodeState{{}, holding(open_leaf(1, 3, 2))}, give)));

    // A whole certificate: the function that owns an int through a stored
    // leaf, and two nodes no edge reaches. The first starts holding a closed
    // null leaf of the box and gives it up on its edge to the second, which
    // terminates.
    resource::Function function = resource_stored::owned_local();
    const auto at = static_cast<std::uint32_t>(function.nodes.size());
    function.logical.push_back(resource_stored::kZ);
    const resource::LogicalVar name{static_cast<std::uint32_t>(function.logical.size() - 1)};
    const resource::Version held{function.versions};
    const resource::Version spare{function.versions + 1};
    function.versions += 2;
    const resource::PointerVar fresh{function.pointers};
    function.pointers += 1;
    function.nodes.push_back(resource::Node{resource::Null{fresh}, {normal(at + 1)}});
    function.nodes.push_back(resource::Node{resource::Terminate{}, {}});
    resource_stored::Plan plan = resource_stored::owned_local_plan();
    resource::NodeState start;
    start.resources.stored = {resource_stored::closed(0, held.value, Nullness::Null)};
    plan.inputs[at] = start;
    plan.steps[{at, 0}] = give;
    resource_stored::Document document;
    CPPL_CHECK(document.produce(function, plan));
    CPPL_CHECK(resource_stored::checked(document.check()));
    // A name for a version nothing holds changes no verdict; a name for the
    // version of the leaf given up refuses the certificate.
    resource::Function& program = document.certificate.functions.front().program;
    program.contents = {resource::Contents{spare, name}};
    CPPL_CHECK(resource_stored::checked(document.check()));
    program.contents = {resource::Contents{held, name}};
    const resource::Verdict verdict = document.check();
    CPPL_CHECK(verdict.assurance == resource::Assurance::Rejected);
    CPPL_CHECK(verdict.refusal.find("MEM-062: a stored leaf is given up only at a version") != std::string::npos);
}

// An indeterminate chunk is taken for initialized only where its range is
// owed empty, so no object is read that was never initialized; initialization
// is forgotten freely; absent storage holds nothing to forget.
// SPEC: MEM-018, MEM-061
CPPL_TEST(AnIndeterminateChunkIsTakenForInitializedOnlyOwedEmpty) {
    resource::ResourceState one;
    one.chunks = {leaf(1, ObjectState::Indeterminate, 3)};
    const auto claimed = steps(one, {resource::Forget{0}});
    CPPL_CHECK(accepted(claimed));
    CPPL_CHECK(claimed->state.resources.chunks.front().state == ObjectState::Initialized);
    CPPL_CHECK(claimed->owed.size() == 1 &&
               owes(claimed->owed, resource::at_most(resource::integer(2), resource::integer(1))));

    resource::ResourceState none = one;
    none.chunks.front().footprint.hi = resource::integer(1);
    const auto empty = steps(none, {resource::Forget{0}});
    CPPL_CHECK(accepted(empty));
    CPPL_CHECK(empty->owed.empty());
    CPPL_CHECK(empty->state.resources.chunks.front().state == ObjectState::Initialized);

    resource::ResourceState known;
    known.chunks = {leaf(1, ObjectState::Initialized, 3)};
    const auto forgotten = steps(known, {resource::Forget{0}});
    CPPL_CHECK(accepted(forgotten));
    CPPL_CHECK(forgotten->owed.empty());
    CPPL_CHECK(forgotten->state.resources.chunks.front().state == ObjectState::Indeterminate);

    resource::ResourceState absent;
    absent.chunks = {leaf(1, ObjectState::Absent, 3)};
    CPPL_CHECK(refused(steps(absent, {resource::Forget{0}}), "MEM-018",
                       "forgets no initialized or indeterminate chunk"));
    CPPL_CHECK(refused(steps(known, {resource::Forget{1}}), "MEM-018",
                       "forgets no initialized or indeterminate chunk"));
}

// The authority of storage a leaf owned is dropped by no step, held or
// guarded; another authority is.
// SPEC: MEM-014, MEM-071
CPPL_TEST(NoStepDropsTheAuthorityALeafOwned) {
    resource::ResourceState owned;
    owned.releases = {authority(true)};
    CPPL_CHECK(refused(steps(owned, {resource::DropRelease{0}}), "MEM-071",
                       "drops the authority of storage a stored leaf owned"));
    resource::ResourceState plain;
    plain.releases = {authority(false)};
    const auto dropped = steps(plain, {resource::DropRelease{0}});
    CPPL_CHECK(accepted(dropped));
    CPPL_CHECK(dropped->state.resources.releases.empty());

    resource::ResourceState guarded;
    guarded.guarded = {resource::Guarded{p(3), block_of(3), {block(ObjectState::Initialized, 2)},
                                         {authority(true)}, {extent()}}};
    CPPL_CHECK(refused(steps(guarded, {resource::DropGuarded{0}}), "MEM-071",
                       "drops guarded storage a stored leaf owned"));
    guarded.guarded.front().releases = {authority(false)};
    const auto unguarded = steps(guarded, {resource::DropGuarded{0}});
    CPPL_CHECK(accepted(unguarded));
    CPPL_CHECK(unguarded->state.resources.guarded.empty());
}

// A node starts only from well-formed stored leaves: the holder whole and
// initialized; open with a pointer variable of the function and owning
// nothing, or closed over what it owns, of a shape a close leaves.
// SPEC: MEM-015, MEM-070, MEM-071
CPPL_TEST(ANodeStartsOnlyFromWellFormedStoredLeaves) {
    const auto starting = [](resource::Stored stored) {
        return node(rules(resource::Null{p(1)}), holding(std::move(stored)), std::nullopt);
    };
    CPPL_CHECK(accepted(starting(open_leaf(1, 3, 2))));
    for (const Nullness nullness : {Nullness::NotNull, Nullness::Null, Nullness::MaybeNull}) {
        CPPL_CHECK(accepted(starting(closed_leaf(1, 3, nullness))));
    }
    std::vector<resource::Stored> malformed(8, open_leaf(1, 3, 2));
    malformed[0].holder.permission = resource::half(resource::Fraction::whole()).value();
    malformed[1].holder.state = ObjectState::Indeterminate;
    malformed[2].holder.state = ObjectState::Absent;
    malformed[3].opened = p(5);
    malformed[4].nullness = Nullness::NotNull;
    malformed[5].owns = one_int();
    malformed[6].opened.reset();
    malformed[7] = closed_leaf(1, 3, Nullness::NotNull);
    malformed[7].owns->stride = 0;
    for (const auto& stored : malformed) {
        CPPL_CHECK(refused(starting(stored), "MEM-015", "holds a malformed permission, form or stride"));
    }
}

} // namespace
