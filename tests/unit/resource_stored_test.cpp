// Stored pointers and the storage they own (SPEC.md MEM-070, MEM-071).
//
// Each test produces the certificate of a hand-built program the way a
// producer does (resource_stored_support.hpp) and puts it to `check`: a
// pointer stored in a leaf, the leaf closed over the int it owns, opened by a
// read of the member, the int deleted and the leaf given up, in one function
// and across a constructor's and a destructor's calls. The nearest negatives
// change one thing each and are refused by the checker, by name.

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_stored_support.hpp"

#include <cstdint>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

using resource::Assurance;
using resource::ObjectState;
using resource_stored::Plan;

const std::string kDigest(64, 'a');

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
        resource_stored::Producer producer{certificate, definitions, obligations, {}};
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

bool checked(const resource::Verdict& verdict) {
    if (verdict.assurance == Assurance::Checked) {
        return true;
    }
    std::cerr << "     not checked: " << verdict.refusal << '\n';
    return false;
}

resource::PointerVar p(std::uint32_t value) {
    return resource::PointerVar{value};
}

// The document of `scope`: Box::Box, Box::~Box and the scope that calls them.
bool box_document(Document& document, const resource::Function& caller, const Plan& plan) {
    return document.produce(resource_stored::make_box(), resource_stored::make_box_plan()) &&
           document.produce(resource_stored::drop_box(), resource_stored::drop_box_plan()) &&
           document.produce(caller, plan);
}

// SPEC: MEM-070, MEM-071
CPPL_TEST(AStoredPointerOwningItsIntIsChecked) {
    Document document;
    CPPL_CHECK(document.produce(resource_stored::owned_local(), resource_stored::owned_local_plan()));
    CPPL_CHECK(checked(document.check()));
}

// The leaf, closed over the int, is not given up while it owns it: that is
// the int's leak, refused (MEM-071).
// SPEC: MEM-071
CPPL_TEST(AStoredLeafThatOwnsIsNotGivenUp) {
    Plan plan = resource_stored::owned_local_plan();
    plan.steps[{4, 0}].push_back(resource::Unhold{0});
    Document document;
    CPPL_CHECK(!document.produce(resource_stored::owned_local(), plan));
    CPPL_CHECK(document.refused_by("MEM-071"));
}

// The int opened from the leaf is not dropped: its authority is owned.
// SPEC: MEM-071
CPPL_TEST(OwnedStorageIsNotDropped) {
    Plan plan = resource_stored::owned_local_plan();
    // Authorities then: the box's, then the int's, owned.
    plan.steps[{7, 0}] = {resource::DropRelease{1}};
    Document document;
    CPPL_CHECK(!document.produce(resource_stored::owned_local(), plan));
    CPPL_CHECK(document.refused_by("MEM-071"));
}

// Once closed, the pointer stored designates nothing the state knows of: an
// access through it, or through any copy, is refused (MEM-013).
// SPEC: MEM-013, MEM-071
CPPL_TEST(ThePointerStoredIsNotUsedOnceClosed) {
    resource::Function function = resource_stored::owned_local();
    function.nodes[resource_stored::kOwnedRead].operation =
        resource::Read{resource::LogicalVar{0}, resource::LogicalVar{1}, p(2), 1, resource::Version{1}};
    Document document;
    CPPL_CHECK(!document.produce(function, resource_stored::owned_local_plan()));
    CPPL_CHECK(document.refused_by("MEM-013"));
}

// The pointer a leaf is open with holds its value until the leaf closes or
// is given up: it is not assigned meanwhile.
// SPEC: MEM-071
CPPL_TEST(ThePointerALeafIsOpenWithKeepsItsValue) {
    resource::Function function = resource_stored::owned_local();
    function.nodes[resource_stored::kOwnedRead + 1].operation = resource::Null{p(3)};
    Document document;
    CPPL_CHECK(!document.produce(function, resource_stored::owned_local_plan()));
    CPPL_CHECK(document.refused_by("MEM-071"));
}

// A leaf closes only over storage it holds whole with its authority, of the
// form it owns: not over storage released already, nor by another form.
// SPEC: MEM-071
CPPL_TEST(ALeafClosesOnlyOverWhatItHolds) {
    Plan released = resource_stored::owned_local_plan();
    released.steps[{resource_stored::kOwnedRelease, 0}] = {
        resource::Close{0, std::nullopt, std::nullopt, resource_stored::one_int()}};
    Document again;
    CPPL_CHECK(!again.produce(resource_stored::owned_local(), released));
    CPPL_CHECK(again.refused_by("MEM-071"));

    resource::Ownership array = resource_stored::one_int();
    array.form = resource::ReleaseForm::DeleteArray;
    Plan other = resource_stored::owned_local_plan();
    other.steps[{4, 0}] = {resource::Close{0, 0, 0, array}};
    Document form;
    CPPL_CHECK(!form.produce(resource_stored::owned_local(), other));
    CPPL_CHECK(form.refused_by("MEM-071"));

    resource::Ownership wide = resource_stored::one_int();
    wide.stride = 2;
    wide.leaves = 2;
    Plan stride = resource_stored::owned_local_plan();
    stride.steps[{4, 0}] = {resource::Close{0, 0, 0, wide}};
    Document strided;
    CPPL_CHECK(!strided.produce(resource_stored::owned_local(), stride));
    CPPL_CHECK(strided.refused_by("MEM-071"));
}

// The constructor stores and closes; the destructor opens, tests, deletes
// and gives the leaf up; the scope calls both, and on the constructor's
// exception ends and releases the box's storage with no destructor run.
// SPEC: MEM-019, MEM-070, MEM-071
CPPL_TEST(AnOwningBoxAcrossItsConstructorAndDestructorIsChecked) {
    Document document;
    CPPL_CHECK(box_document(document, resource_stored::scope(), resource_stored::scope_plan()));
    CPPL_CHECK(checked(document.check()));
}

// The destructor requires the leaf maybe null: the caller weakens what it
// knows first, and a leaf known not null does not meet it as it stands.
// SPEC: MEM-071
CPPL_TEST(ALeafKnownNotNullIsWeakenedBeforeTheDestructor) {
    Plan plan = resource_stored::scope_plan();
    plan.steps.erase({2, 0});
    Document document;
    CPPL_CHECK(!box_document(document, resource_stored::scope(), plan));
    CPPL_CHECK(document.refused_by("MEM-071"));
}

// A scope that ends the box without its destructor would leak the int: the
// leaf is not given up while it owns it.
// SPEC: MEM-071
CPPL_TEST(ABoxEndedWithoutItsDestructorIsRefused) {
    resource::Function function = resource_stored::scope();
    function.nodes[resource_stored::kScopeDestructor].operation = resource::Copy{p(1), p(1)};
    Plan plan = resource_stored::scope_plan();
    plan.instantiations.erase(resource_stored::kScopeDestructor);
    plan.steps[{2, 0}] = {resource::Unhold{0}};
    Document document;
    CPPL_CHECK(!box_document(document, function, plan));
    CPPL_CHECK(document.refused_by("MEM-071"));
}

// A destructor that forgets `delete p` cannot drop the int it opened.
// SPEC: MEM-071
CPPL_TEST(ADestructorThatDoesNotReleaseIsRefused) {
    resource::Function function = resource_stored::drop_box();
    function.nodes[3].operation = resource::Copy{p(1), p(1)};
    Plan plan = resource_stored::drop_box_plan();
    // Chunks then: the int's, ended, and the leaf given up.
    plan.steps[{3, 0}] = {resource::Unhold{0}, resource::DropChunk{0}, resource::DropRelease{0}};
    Document document;
    CPPL_CHECK(!document.produce(function, plan));
    CPPL_CHECK(document.refused_by("MEM-071"));
}

// A destructor that deletes twice: the second release holds no storage.
// SPEC: MEM-012, MEM-017
CPPL_TEST(ADestructorThatReleasesTwiceIsRefused) {
    resource::Function function = resource_stored::drop_box();
    function.nodes[3].edges = {resource_stored::normal(5)};
    function.nodes.push_back(resource::Node{resource::Release{p(1), resource::ReleaseForm::DeleteScalar, {}},
                                            {resource_stored::normal(4)}});
    Plan plan = resource_stored::drop_box_plan();
    plan.steps.erase({3, 0});
    plan.steps[{5, 0}] = {resource::Unhold{0}};
    Document document;
    CPPL_CHECK(!document.produce(function, plan));
    CPPL_CHECK(document.refused_by("MEM-017"));
}

// No summary holds a leaf open, and no trusted boundary grants one.
// SPEC: MEM-070, MEM-071
CPPL_TEST(NoSummaryHoldsALeafOpenAndNoBoundaryGrantsOne) {
    resource::Function open = resource_stored::drop_box();
    resource::Stored& leaf = open.contract.pre.stored.front();
    leaf.opened = p(0);
    leaf.nullness = resource::Nullness::Null;
    leaf.owns.reset();
    Document summary;
    CPPL_CHECK(!summary.produce(open, resource_stored::drop_box_plan()));
    CPPL_CHECK(summary.refused_by("MEM-071"));

    resource::Function granted;
    granted.contract.symbol = "c:@F@granted#";
    granted.contract.implementation = "sha256:granted";
    granted.regions = 1;
    granted.versions = 1;
    resource::Assume assume;
    assume.boundary = "a boundary";
    assume.granted.stored = {resource_stored::closed(0, 0, resource::Nullness::Null)};
    granted.nodes = {resource::Node{assume, {resource_stored::normal(1)}}, resource::Node{resource::Return{}, {}}};
    Document boundary;
    CPPL_CHECK(!boundary.produce(granted, {}));
    CPPL_CHECK(boundary.refused_by("MEM-070"));
}

// The int opened from the leaf goes to a callee only where its summary keeps
// it from being dropped: an asserted `void sink(int*)` that requires the
// storage and its authority, owned or not.
// SPEC: MEM-019, MEM-071
CPPL_TEST(OwnedStorageMeetsOnlyARequirementThatKeepsIt) {
    for (const bool owned : {false, true}) {
        resource::Summary sink;
        sink.symbol = "c:@F@sink#*I#";
        sink.implementation = "sha256:sink";
        sink.origin = resource::SummaryOrigin::Asserted;
        sink.pointer_parameters = 1;
        sink.regions = 1;
        sink.pre.chunks = {resource::Chunk{resource_stored::leaves(0, 1, 1), resource::Fraction::whole(),
                                           ObjectState::Absent, resource::Version{0}}};
        sink.pre.releases = {resource::ReleaseToken{resource::RegionVar{0}, resource::ReleaseForm::DeleteScalar,
                                                    {}, owned}};
        resource::Function function = resource_stored::owned_local();
        function.callees = {resource::Callee{sink.symbol, sink.implementation}};
        resource::Call call;
        call.pointers = {p(3)};
        function.nodes[resource_stored::kOwnedRelease].operation = call;
        Plan plan = resource_stored::owned_local_plan();
        resource::Instantiation with;
        with.regions = {resource::RegionVar{2}};
        with.generations = {resource::Generation{0}};
        with.versions = {resource::Version{5}};
        plan.instantiations[resource_stored::kOwnedRelease] = with;
        Document document;
        document.certificate.imports = {sink};
        const bool made = document.produce(function, plan);
        if (owned) {
            CPPL_CHECK(made);
            CPPL_CHECK(document.check().assurance == Assurance::Conditional);
        } else {
            CPPL_CHECK(!made);
            CPPL_CHECK(document.refused_by("MEM-019"));
        }
    }
}

} // namespace
