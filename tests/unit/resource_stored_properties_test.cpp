// What the rules of a stored pointer establish, one property a test (SPEC.md
// MEM-070, MEM-071): the leaf is held by its stored leaf alone; it is
// initialized and holds the value of the pointer stored; the value read
// designates what the value stored does; storing and owning conserve whole
// permission; ownership moves with the leaf through a summary; a leaf is
// null, not null or either, and opens accordingly; owned storage opens in a
// region mentioned nowhere; it is released by the authority its leaf held;
// and one block is owned by one leaf.
//
// Each test checks the certificate of a hand-built program
// (resource_stored_support.hpp, and the programs below), refuses the nearest
// programs that break the property, by the checker's rule, and then forges
// the checked certificate -- one node's input or one instantiation changed to
// say what the property denies -- and requires `check` to reject it. No kernel
// runs: every refusal here is a rule's (unit_resource_stored_rules_test reads
// the propositions the rules owe).
//
// SPEC: MEM-008, MEM-011, MEM-012, MEM-013, MEM-018, MEM-070, MEM-071

#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/testing/test.hpp"
#include "resource_stored_support.hpp"

#include <cstddef>
#include <cstdint>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace {

namespace resource = cppl::resource;

using resource::Assurance;
using resource::EdgeKind;
using resource::ObjectState;
using resource_stored::checked;
using resource_stored::Document;
using resource_stored::drop_box;
using resource_stored::drop_box_plan;
using resource_stored::edge;
using resource_stored::kOwnedRead;
using resource_stored::kOwnedRelease;
using resource_stored::kScopeDestructor;
using resource_stored::make_box;
using resource_stored::make_box_plan;
using resource_stored::normal;
using resource_stored::one_int;
using resource_stored::owned_local;
using resource_stored::owned_local_plan;
using resource_stored::Plan;

resource::PointerVar p(std::uint32_t value) {
    return resource::PointerVar{value};
}

// ---------------------------------------------------------------------------
// The program of `owned_local` with the leaf left open: the member is read
// while the pointer stored is still at hand, and the int is read, ended and
// deleted through the value read.
//
//    4 store p2 into p4's leaf 0     7 end p3
//    5 p3 := read the stored leaf    8 release p3 (delete)
//    6 x := *p3                      9 end p4          (unhold first)
resource::Function aliased_local() {
    resource::Function function = owned_local();
    function.nodes[6].operation =
        resource::Read{resource::LogicalVar{0}, resource::LogicalVar{1}, p(3), 1, resource::Version{1}};
    return function;
}

Plan aliased_plan() {
    Plan plan;
    plan.steps[{kOwnedRelease, 0}] = {resource::Unhold{0}};
    return plan;
}

// ---------------------------------------------------------------------------
// struct Box { int* p; }; void none() { Box b; b.p = nullptr; int* r = b.p; }
//
//   pointers: 0 the box's storage, 1 the box, 2 the null pointer stored, 3
//             the value read
//   regions:  0 the box (automatic), 1 the region the read names, in which
//             nothing opens
//
//    0 p0 := acquire 1 leaf (automatic)   4 p3 := read the stored leaf
//    1 p1 := begin p0, indeterminate      5 end p1         (unhold first)
//    2 p2 := null                         6 release p0 (scope end)
//    3 store p2 into p1's leaf 0          7 return
//       (closed null after)
resource::Function null_local() {
    resource::Function function;
    function.contract.symbol = "c:@F@none#";
    function.contract.implementation = "sha256:none";
    function.logical = {resource_stored::kZ, resource_stored::kZ};
    function.pointers = 4;
    function.regions = 2;
    function.versions = 5;
    resource::Acquire box;
    box.result = p(0);
    box.region = resource::RegionVar{0};
    box.storage = resource::StorageKind::Automatic;
    box.form = resource::ReleaseForm::ScopeEnd;
    box.leaves = resource::integer(1);
    function.nodes = {
        resource::Node{box, {normal(1)}},
        resource::Node{resource::Begin{p(1), p(0), 1, 1, ObjectState::Indeterminate, resource::Version{1}},
                       {normal(2)}},
        resource::Node{resource::Null{p(2)}, {normal(3)}},
        resource::Node{resource::Store{p(1), 0, p(2), resource::Version{2}}, {normal(4)}},
        resource::Node{resource::ReadStored{p(3), p(1), 0, resource::RegionVar{1}, resource::Version{4}},
                       {normal(5)}},
        resource::Node{resource::End{p(1), 1, resource::Version{3}}, {normal(6)}},
        resource::Node{resource::Release{p(0), resource::ReleaseForm::ScopeEnd, {}}, {normal(7)}},
        resource::Node{resource::Return{}, {}},
    };
    return function;
}

Plan null_plan() {
    Plan plan;
    plan.steps[{3, 0}] = {resource::Close{0, std::nullopt, std::nullopt, one_int()}};
    plan.steps[{4, 0}] = {resource::Unhold{0}};
    return plan;
}

// ---------------------------------------------------------------------------
// struct Pair { int* a; int* b; }; one `new int` stored in both members: the
// first owns it, and the second, which holds the same value, is given up.
//
//   pointers: 0 the pair's storage, 1 the int's storage, 2 the int, 3 the
//             value read, 4 the pair
//   regions:  0 the pair (automatic), 1 the int, 2 the int reopened
//
//    0 p1 := acquire 1 leaf (new)            6 p3 := read the stored leaf 0
//    1 p2 := begin p1, initialized           7 end p3
//    2 p0 := acquire 2 leaves (automatic)    8 release p3 (delete)
//    3 p4 := begin p0, indeterminate         9 end p4
//       (split into its leaves after)           (leaf 0 given up and the
//    4 store p2 into p4's leaf 0                 leaves joined first)
//    5 store p2 into p4's leaf 1            10 release p0 (scope end)
//       (leaf 0 closed over the int and     11 return
//        leaf 1 given up after)             12 unwind
resource::Function shared_local() {
    resource::Function function;
    function.contract.symbol = "c:@F@shared#";
    function.contract.implementation = "sha256:shared";
    function.contract.exceptional = resource::Outcome{};
    function.pointers = 5;
    function.regions = 3;
    function.versions = 9;
    resource::Acquire heap;
    heap.result = p(1);
    heap.region = resource::RegionVar{1};
    heap.storage = resource::StorageKind::Dynamic;
    heap.form = resource::ReleaseForm::DeleteScalar;
    heap.leaves = resource::integer(1);
    resource::Acquire pair;
    pair.result = p(0);
    pair.region = resource::RegionVar{0};
    pair.storage = resource::StorageKind::Automatic;
    pair.form = resource::ReleaseForm::ScopeEnd;
    pair.leaves = resource::integer(2);
    function.nodes = {
        resource::Node{heap, {normal(1), edge(EdgeKind::Exceptional, 12)}},
        resource::Node{resource::Begin{p(2), p(1), 1, 1, ObjectState::Initialized, resource::Version{1}}, {normal(2)}},
        resource::Node{pair, {normal(3)}},
        resource::Node{resource::Begin{p(4), p(0), 2, 2, ObjectState::Indeterminate, resource::Version{2}},
                       {normal(4)}},
        resource::Node{resource::Store{p(4), 0, p(2), resource::Version{3}}, {normal(5)}},
        resource::Node{resource::Store{p(4), 1, p(2), resource::Version{4}}, {normal(6)}},
        resource::Node{resource::ReadStored{p(3), p(4), 0, resource::RegionVar{2}, resource::Version{5}},
                       {normal(7)}},
        resource::Node{resource::End{p(3), 1, resource::Version{6}}, {normal(8)}},
        resource::Node{resource::Release{p(3), resource::ReleaseForm::DeleteScalar, {}}, {normal(9)}},
        resource::Node{resource::End{p(4), 2, resource::Version{8}}, {normal(10)}},
        resource::Node{resource::Release{p(0), resource::ReleaseForm::ScopeEnd, {}}, {normal(11)}},
        resource::Node{resource::Return{}, {}},
        resource::Node{resource::Unwind{}, {}},
    };
    return function;
}

Plan shared_plan() {
    Plan plan;
    // Chunks then: the int's, then the pair's.
    plan.steps[{3, 0}] = {resource::SplitRange{1, resource::integer(1)}};
    plan.steps[{5, 0}] = {resource::Close{0, 0, 0, one_int()}, resource::Unhold{1}};
    // Chunks then: leaf 1's, then leaf 0's given up.
    plan.steps[{8, 0}] = {resource::Unhold{0}, resource::JoinRange{1, 0, resource::Version{7}}};
    return plan;
}

// ---------------------------------------------------------------------------
// void keep(Box&): it requires the box's leaf closed over an int it may own,
// and gives it back as it took it.
resource::Function keep_box() {
    resource::Function function;
    function.contract = resource_stored::drop_box_contract();
    function.contract.symbol = "c:@F@keep#&$@S@Box#";
    function.contract.implementation = "sha256:keep";
    function.contract.normal.state = function.contract.pre;
    function.pointers = 1;
    function.regions = 1;
    function.versions = 1;
    function.nodes = {resource::Node{resource::Return{}, {}}};
    return function;
}

// `scope` with a call of `keep` between the constructor's and the
// destructor's: node 10, which the constructor's normal edge now leads to.
resource::Function kept_scope() {
    resource::Function function = resource_stored::scope();
    const resource::Summary keep = keep_box().contract;
    function.callees.push_back(resource::Callee{keep.symbol, keep.implementation});
    resource::Call hold;
    hold.callee = 2;
    hold.pointers = {p(1)};
    function.nodes[2].edges = {normal(10), edge(EdgeKind::Exceptional, 7)};
    function.nodes.push_back(resource::Node{hold, {normal(kScopeDestructor)}});
    return function;
}

Plan kept_plan() {
    Plan plan = resource_stored::scope_plan();
    plan.instantiations[10] = resource_stored::box_at({2});
    return plan;
}

// The constructor, the destructor and a caller of both.
bool boxes(Document& document, const resource::Function& caller, const Plan& plan) {
    return document.produce(make_box(), make_box_plan()) && document.produce(drop_box(), drop_box_plan()) &&
           document.produce(caller, plan);
}

bool says(const Document& document, std::string_view what) {
    if (document.refusal.find(what) != std::string::npos) {
        return true;
    }
    std::cerr << "     refused otherwise: '" << document.refusal << "'\n";
    return false;
}

resource::ResourceState& input(resource::Certificate& certificate, std::size_t function, std::uint32_t node) {
    return certificate.functions[function].nodes[node].input.resources;
}

// The certificate of `document` with one thing changed by `forge`: rejected
// by the checker, under `rule`.
template <typename Forge> bool forged(const Document& document, const Forge& forge, std::string_view rule) {
    resource::Certificate certificate = document.certificate;
    forge(certificate);
    resource::Evidence evidence;
    evidence.digest = resource_stored::kDigest;
    evidence.context = &document.definitions;
    evidence.obligations = document.obligations;
    const resource::Verdict verdict = resource::check(certificate, evidence, {});
    if (verdict.assurance != Assurance::Rejected) {
        std::cerr << "     a forged certificate is not rejected\n";
        return false;
    }
    if (verdict.refusal.find(std::string(rule) + ": ") == std::string::npos) {
        std::cerr << "     rejected otherwise: '" << verdict.refusal << "'\n";
        return false;
    }
    return true;
}

// Stored-leaf exclusivity: while a leaf is stored, no chunk of it is held.
// SPEC: MEM-070
CPPL_TEST(ALeafIsHeldByItsStoredLeafAlone) {
    Document document;
    CPPL_CHECK(document.produce(owned_local(), owned_local_plan()));
    CPPL_CHECK(checked(document.check()));

    // A second store to the leaf, a write to it and the end of its object
    // find no chunk of it.
    const std::vector<resource::Operation> uses = {
        resource::Store{p(4), 0, p(2), resource::Version{4}},
        resource::Write{p(4), 1, resource::Version{4}},
        resource::End{p(4), 1, resource::Version{4}},
    };
    for (const auto& use : uses) {
        resource::Function function = owned_local();
        function.nodes[kOwnedRead].operation = use;
        Document twin;
        CPPL_CHECK(!twin.produce(function, owned_local_plan()));
        CPPL_CHECK(twin.refused_by("MEM-017") && says(twin, "names no chunk it holds"));
    }

    // Forged: the leaf's chunk held beside its stored leaf; the stored leaf
    // held twice.
    const auto beside = [](resource::Certificate& certificate) {
        auto& state = input(certificate, 0, kOwnedRead);
        state.chunks.push_back(state.stored.front().holder);
    };
    CPPL_CHECK(forged(document, beside, "MEM-018"));
    const auto twice = [](resource::Certificate& certificate) {
        auto& state = input(certificate, 0, kOwnedRead);
        state.stored.push_back(state.stored.front());
    };
    CPPL_CHECK(forged(document, twice, "MEM-018"));
}

// Initialized value identity: the leaf is initialized by the store, at the
// store's version, and holds the value of the pointer stored, which keeps
// that value while the leaf is open with it.
// SPEC: MEM-070, MEM-071
CPPL_TEST(AStoredLeafIsInitializedAndHoldsTheValueOfThePointerStored) {
    Document document;
    CPPL_CHECK(document.produce(aliased_local(), aliased_plan()));
    CPPL_CHECK(checked(document.check()));

    resource::Function assigned = aliased_local();
    assigned.nodes[kOwnedRead].operation = resource::Null{p(2)};
    Document twin;
    CPPL_CHECK(!twin.produce(assigned, aliased_plan()));
    CPPL_CHECK(twin.refused_by("MEM-071") && says(twin, "a stored leaf open with it"));

    // Forged: the leaf open with another pointer; the leaf given up for a
    // chunk that is not initialized, or at the version it had before the
    // store.
    const auto other = [](resource::Certificate& certificate) {
        input(certificate, 0, kOwnedRead).stored.front().opened = p(1);
    };
    CPPL_CHECK(forged(document, other, "MEM-018"));
    const auto raw = [](resource::Certificate& certificate) {
        input(certificate, 0, 9).chunks.front().state = ObjectState::Indeterminate;
    };
    CPPL_CHECK(forged(document, raw, "MEM-018"));
    const auto before = [](resource::Certificate& certificate) {
        input(certificate, 0, 9).chunks.front().version = resource::Version{2};
    };
    CPPL_CHECK(forged(document, before, "MEM-018"));
}

// Pointer provenance: the value read designates what the value stored
// designates when it is read, and nothing more.
// SPEC: MEM-013, MEM-070
CPPL_TEST(TheValueReadDesignatesWhatTheValueStoredDoesAndNoMore) {
    Document document;
    CPPL_CHECK(document.produce(aliased_local(), aliased_plan()));
    CPPL_CHECK(checked(document.check()));

    // A pointer that designates nothing, stored and read back, designates
    // nothing.
    resource::Function unknown = aliased_local();
    unknown.pointers = 6;
    unknown.nodes[4].operation = resource::Store{p(4), 0, p(5), resource::Version{3}};
    Document nothing;
    CPPL_CHECK(!nothing.produce(unknown, aliased_plan()));
    CPPL_CHECK(nothing.refused_by("MEM-013") && says(nothing, "designates nothing"));

    // The int deleted before the member is read: the value read is the
    // stale pointer's, and no chunk is held to read through it.
    resource::Function stale = aliased_local();
    stale.nodes[5].operation = resource::End{p(2), 1, resource::Version{5}};
    stale.nodes[6].operation = resource::Release{p(2), resource::ReleaseForm::DeleteScalar, {}};
    stale.nodes[7].operation =
        resource::ReadStored{p(3), p(4), 0, resource::RegionVar{2}, resource::Version{4}};
    stale.nodes[8].operation =
        resource::Read{resource::LogicalVar{0}, resource::LogicalVar{1}, p(3), 1, resource::Version{1}};
    Document dangling;
    CPPL_CHECK(!dangling.produce(stale, {}));
    CPPL_CHECK(dangling.refused_by("MEM-017") && says(dangling, "names no chunk it holds"));

    // Forged: the value read designating the box, which the value stored
    // does not.
    const auto elsewhere = [](resource::Certificate& certificate) {
        for (auto& fact : input(certificate, 0, 6).provenance) {
            if (fact.pointer == p(3)) {
                fact = resource_stored::designates(3, 0);
            }
        }
    };
    CPPL_CHECK(forged(document, elsewhere, "MEM-018"));
}

// Permission conservation: a store takes the leaf whole and its end gives it
// back whole; a close takes the block whole and its opening gives it back
// whole, once.
// SPEC: MEM-011, MEM-070, MEM-071
CPPL_TEST(StoringAndOwningConserveWholePermission) {
    Document document;
    CPPL_CHECK(document.produce(owned_local(), owned_local_plan()));
    CPPL_CHECK(checked(document.check()));

    // A share of the leaf is not stored to. Chunks then: the int's, the box's.
    Plan shared = owned_local_plan();
    shared.steps[{3, 0}] = {resource::SplitPermission{1}};
    Document leaf;
    CPPL_CHECK(!leaf.produce(owned_local(), shared));
    CPPL_CHECK(leaf.refused_by("MEM-011"));
    // A share of the block is not owned.
    Plan halved = owned_local_plan();
    halved.steps[{4, 0}] = {resource::SplitPermission{0}, resource::Close{0, 0, 0, one_int()}};
    Document block;
    CPPL_CHECK(!block.produce(owned_local(), halved));
    CPPL_CHECK(block.refused_by("MEM-071") && says(block, "not the whole storage"));

    // Forged: the leaf held by half; the storage opened from the leaf held
    // twice.
    const auto half = [](resource::Certificate& certificate) {
        input(certificate, 0, kOwnedRead).stored.front().holder.permission =
            resource::half(resource::Fraction::whole()).value();
    };
    CPPL_CHECK(forged(document, half, "MEM-018"));
    const auto twice = [](resource::Certificate& certificate) {
        auto& chunks = input(certificate, 0, kOwnedRead + 1).chunks;
        chunks.push_back(chunks.front());
    };
    CPPL_CHECK(forged(document, twice, "MEM-018"));
}

// Ownership transfer: a closed leaf goes to a callee and comes back with
// what it owns, exactly as the summaries state it, and is the caller's no
// longer once a callee has taken it.
// SPEC: MEM-019, MEM-071
CPPL_TEST(OwnershipMovesWithTheLeafThroughASummary) {
    Document document;
    CPPL_CHECK(document.produce(make_box(), make_box_plan()) && document.produce(drop_box(), drop_box_plan()) &&
               document.produce(keep_box(), {}) && document.produce(kept_scope(), kept_plan()));
    CPPL_CHECK(checked(document.check()));

    // The leaf read after the destructor took it.
    resource::Function after = resource_stored::scope();
    after.nodes[4].operation =
        resource::ReadStored{p(0), p(1), 0, resource::RegionVar{0}, resource::Version{4}};
    Document twin;
    CPPL_CHECK(!boxes(twin, after, resource_stored::scope_plan()));
    CPPL_CHECK(twin.refused_by("MEM-070") && says(twin, "names no stored leaf it holds"));

    // Forged, in the scope's certificate: the leaf still the caller's after
    // the call that took it; the call instantiated at another version of the
    // leaf than the one held.
    Document plain;
    CPPL_CHECK(boxes(plain, resource_stored::scope(), resource_stored::scope_plan()));
    CPPL_CHECK(checked(plain.check()));
    const auto kept = [](resource::Certificate& certificate) {
        input(certificate, 2, 4).stored.push_back(resource_stored::closed(0, 2, resource::Nullness::MaybeNull));
    };
    CPPL_CHECK(forged(plain, kept, "MEM-018"));
    const auto another = [](resource::Certificate& certificate) {
        certificate.functions[2].nodes[kScopeDestructor].instantiation->versions = {resource::Version{1}};
    };
    CPPL_CHECK(forged(plain, another, "MEM-071"));
}

// Nullability: a null pointer stored owns nothing and reads back null; what
// a leaf that may be null owns is reached only past a test of the pointer
// read; a leaf that may own is not given up as if it were null.
// SPEC: MEM-013, MEM-014, MEM-071
CPPL_TEST(ALeafIsNullNotNullOrEitherAndOpensAccordingly) {
    Document document;
    CPPL_CHECK(document.produce(null_local(), null_plan()));
    CPPL_CHECK(checked(document.check()));

    // A null pointer closed over storage. Nothing is held to close over; the
    // step is refused for the null pointer before it looks.
    Plan owning = null_plan();
    owning.steps[{3, 0}] = {resource::Close{0, 0, 0, one_int()}};
    Document over;
    CPPL_CHECK(!over.produce(null_local(), owning));
    CPPL_CHECK(over.refused_by("MEM-071") && says(over, "a stored null pointer owns nothing"));
    // A read through the pointer read from a null leaf.
    resource::Function through = null_local();
    through.nodes[5].operation =
        resource::Read{resource::LogicalVar{0}, resource::LogicalVar{1}, p(3), 1, resource::Version{2}};
    Document read;
    CPPL_CHECK(!read.produce(through, null_plan()));
    CPPL_CHECK(read.refused_by("MEM-013"));
    // The leaf weakened to maybe null, then given up.
    Plan weakened = null_plan();
    weakened.steps[{3, 0}].push_back(resource::Weaken{0});
    weakened.steps[{3, 0}].push_back(resource::Unhold{0});
    Document either;
    CPPL_CHECK(!either.produce(null_local(), weakened));
    CPPL_CHECK(either.refused_by("MEM-071") && says(either, "may own storage"));
    // The destructor ending what its leaf may own without testing the
    // pointer it read.
    resource::Function untested = drop_box();
    untested.nodes[1] = resource::Node{resource::End{p(1), 1, resource::Version{2}}, {normal(2)}};
    Document unguarded;
    CPPL_CHECK(!unguarded.produce(untested, drop_box_plan()));
    CPPL_CHECK(unguarded.refused_by("MEM-013"));

    // Forged: in the destructor's certificate, what the pointer read guards
    // held as if the pointer were known not null; in the null program's, the
    // null leaf closed as owning.
    Document destructor;
    CPPL_CHECK(destructor.produce(drop_box(), drop_box_plan()));
    CPPL_CHECK(checked(destructor.check()));
    const auto opened = [](resource::Certificate& certificate) {
        auto& state = input(certificate, 0, 1);
        const resource::Guarded guarded = state.guarded.front();
        state.guarded.clear();
        state.chunks = guarded.chunks;
        state.releases = guarded.releases;
        state.provenance.push_back(guarded.provenance);
        state.extents = guarded.extents;
    };
    CPPL_CHECK(forged(destructor, opened, "MEM-018"));
    const auto owner = [](resource::Certificate& certificate) {
        input(certificate, 0, 4).stored.front().nullness = resource::Nullness::NotNull;
    };
    CPPL_CHECK(forged(document, owner, "MEM-018"));
}

// Region freshness: the storage a leaf owns opens in a region no atom or
// fact of the state mentions, and none of the contract's.
// SPEC: MEM-008, MEM-071
CPPL_TEST(OwnedStorageOpensInARegionMentionedNowhere) {
    Document document;
    CPPL_CHECK(document.produce(owned_local(), owned_local_plan()));
    CPPL_CHECK(checked(document.check()));

    // The region the int was allocated in is mentioned nowhere once the leaf
    // has closed over it: the storage opens there as well.
    resource::Function reused = owned_local();
    reused.nodes[kOwnedRead].operation =
        resource::ReadStored{p(3), p(4), 0, resource::RegionVar{1}, resource::Version{4}};
    Document again;
    CPPL_CHECK(again.produce(reused, owned_local_plan()));
    CPPL_CHECK(checked(again.check()));

    // Not in the box's region, which the state mentions, nor in a region the
    // function does not have.
    for (const std::uint32_t region : {0U, 3U}) {
        resource::Function function = owned_local();
        function.nodes[kOwnedRead].operation =
            resource::ReadStored{p(3), p(4), 0, resource::RegionVar{region}, resource::Version{4}};
        Document twin;
        CPPL_CHECK(!twin.produce(function, owned_local_plan()));
        CPPL_CHECK(twin.refused_by("MEM-008"));
    }
    // Nor, in the destructor, in the region of its contract.
    resource::Function destructor = drop_box();
    destructor.nodes[0].operation =
        resource::ReadStored{p(1), p(0), 0, resource::RegionVar{0}, resource::Version{1}};
    Document contract;
    CPPL_CHECK(!contract.produce(destructor, drop_box_plan()));
    CPPL_CHECK(contract.refused_by("MEM-008"));

    // Forged: the region named by a fact before the storage opens in it.
    const auto named = [](resource::Certificate& certificate) {
        input(certificate, 0, kOwnedRead)
            .extents.push_back(resource::RegionExtent{resource::RegionVar{2}, resource::integer(1),
                                                      resource::StorageKind::Dynamic});
    };
    CPPL_CHECK(forged(document, named, "MEM-018"));
}

// Release authority: owned storage is released through the value read from
// its leaf, by the form the leaf owned it by, and the authority is spent by
// that release; the leaf's own storage is not released while it is stored.
// SPEC: MEM-012, MEM-013, MEM-071
CPPL_TEST(OwnedStorageIsReleasedByTheAuthorityItsLeafHeld) {
    Document document;
    CPPL_CHECK(document.produce(owned_local(), owned_local_plan()));
    CPPL_CHECK(checked(document.check()));

    resource::Function array = owned_local();
    array.nodes[kOwnedRelease].operation = resource::Release{p(3), resource::ReleaseForm::DeleteArray, {}};
    Document form;
    CPPL_CHECK(!form.produce(array, owned_local_plan()));
    CPPL_CHECK(form.refused_by("MEM-012"));
    // Through the pointer first stored, which designates nothing since the
    // leaf closed over the int.
    resource::Function first = owned_local();
    first.nodes[kOwnedRelease].operation = resource::Release{p(2), resource::ReleaseForm::DeleteScalar, {}};
    Document name;
    CPPL_CHECK(!name.produce(first, owned_local_plan()));
    CPPL_CHECK(name.refused_by("MEM-013"));
    // The box's storage released while its leaf is stored.
    resource::Function early = owned_local();
    early.nodes[9].operation = resource::Release{p(0), resource::ReleaseForm::ScopeEnd, {}};
    Plan held = owned_local_plan();
    held.steps.erase({kOwnedRelease, 0});
    Document box;
    CPPL_CHECK(!box.produce(early, held));
    CPPL_CHECK(box.refused_by("MEM-017") && says(box, "names no chunk it holds"));

    // Forged: the owned authority kept after the release that spent it; the
    // authority opened from the leaf by another form than the leaf owned.
    const auto kept = [](resource::Certificate& certificate) {
        input(certificate, 0, 9)
            .releases.push_back(
                resource::ReleaseToken{resource::RegionVar{2}, resource::ReleaseForm::DeleteScalar, {}, true});
    };
    CPPL_CHECK(forged(document, kept, "MEM-018"));
    const auto other = [](resource::Certificate& certificate) {
        for (auto& token : input(certificate, 0, kOwnedRead + 1).releases) {
            if (token.owned) {
                token.form = resource::ReleaseForm::DeleteArray;
            }
        }
    };
    CPPL_CHECK(forged(document, other, "MEM-018"));
}

// Absence of duplicate ownership: of two leaves holding one pointer, one
// closes over the block; the other is given up, and no state holds the block
// beside the leaf that owns it.
// SPEC: MEM-013, MEM-071
CPPL_TEST(OneBlockIsOwnedByOneLeaf) {
    Document document;
    CPPL_CHECK(document.produce(shared_local(), shared_plan()));
    CPPL_CHECK(checked(document.check()));

    // The second leaf closed too: its pointer designates nothing since the
    // first closed over the block.
    Plan both = shared_plan();
    both.steps[{5, 0}] = {resource::Close{0, 0, 0, one_int()},
                          resource::Close{1, std::nullopt, std::nullopt, one_int()}};
    Document twin;
    CPPL_CHECK(!twin.produce(shared_local(), both));
    CPPL_CHECK(twin.refused_by("MEM-013") && says(twin, "knows nothing of"));

    // Forged: both leaves closed as owning; and, where one leaf owns the
    // block, the block's chunk and authority held beside it.
    const auto doubled = [](resource::Certificate& certificate) {
        auto& state = input(certificate, 0, 6);
        resource::Stored second = state.stored.front();
        second.holder = state.chunks.front();
        state.chunks.clear();
        state.stored.push_back(second);
    };
    CPPL_CHECK(forged(document, doubled, "MEM-018"));
    Document owned;
    CPPL_CHECK(owned.produce(owned_local(), owned_local_plan()));
    CPPL_CHECK(checked(owned.check()));
    const auto beside = [](resource::Certificate& certificate) {
        auto& state = input(certificate, 0, kOwnedRead);
        state.chunks.push_back(resource::Chunk{resource_stored::leaves(1, 0, 1), resource::Fraction::whole(),
                                               ObjectState::Initialized, resource::Version{1}});
        state.releases.push_back(
            resource::ReleaseToken{resource::RegionVar{1}, resource::ReleaseForm::DeleteScalar, {}, false});
    };
    CPPL_CHECK(forged(owned, beside, "MEM-018"));
}

} // namespace
