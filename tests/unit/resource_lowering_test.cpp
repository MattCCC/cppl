// The lowering of a resource contract into the summary the resource calculus
// checks calls against, and of a call into its instantiation (SPEC.md MEM-019,
// MEM-027 to MEM-033; RFC 0031 MSP-009, MSP-045, MSP-046, MSP-056).
//
// Each contract is of `f(T* p, U* q, @Z n)`: pointer parameters p and q, with
// elements of 1 and 4 leaves, and the logical parameter n, variable 0. A
// summary is what a contract states; whether a body or a call meets it is the
// checker's to decide (MEM-021), so these state shapes and refusals only.

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/resource_contract.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"

#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace obligations = cppl::obligations;
namespace resource = cppl::resource;

using Kind = obligations::ResourceClauseKind;
using obligations::ResourceClause;
using obligations::ResourcePointer;
using resource::Chunk;
using resource::Footprint;
using resource::Fraction;
using resource::Generation;
using resource::ObjectState;
using resource::PointerVar;
using resource::Provenance;
using resource::RegionVar;
using resource::ReleaseForm;
using resource::ReleaseToken;
using resource::Version;

const kernel::Type kZ{kernel::kMathInteger};

kernel::Term var(std::uint32_t index) {
    return kernel::Term::variable(kernel::VarIndex{index});
}

kernel::Term z(kernel::Wide value) {
    return resource::integer(value);
}

const ResourcePointer kP{false, 0};
const ResourcePointer kQ{false, 1};
const ResourcePointer kResult{true, 0};

ResourceClause clause(Kind kind, std::vector<ResourcePointer> pointers, std::vector<kernel::Term> extents = {},
                      bool guarded = false) {
    ResourceClause made;
    made.kind = kind;
    made.pointers = std::move(pointers);
    made.extents = std::move(extents);
    made.guarded = guarded;
    return made;
}

ResourceClause guarded(Kind kind, ResourcePointer pointer) {
    return clause(kind, {pointer}, {}, true);
}

obligations::ResourceContract contract(std::vector<ResourceClause> pre, std::vector<ResourceClause> post = {},
                                       bool returns_pointer = false) {
    obligations::ResourceContract made;
    made.symbol = "c:@F@f";
    made.implementation = "implementation";
    made.logical_parameters = {kZ};
    made.pointer_strides = {1, 4};
    if (returns_pointer) {
        made.result_stride = 1;
    }
    made.preconditions = std::move(pre);
    made.postconditions = std::move(post);
    return made;
}

// The rule and message of the refusal, or empty where the contract lowers.
std::string refusal(const obligations::ResourceContract& stated) {
    const auto lowered = obligations::lower_resource_contract(stated);
    return lowered.has_value() ? std::string{} : lowered.error().rule + ": " + lowered.error().message;
}

bool refused_by(const obligations::ResourceContract& stated, std::string_view rule) {
    return refusal(stated).starts_with(rule);
}

resource::Summary lowered(const obligations::ResourceContract& stated) {
    auto summary = obligations::lower_resource_contract(stated);
    CPPL_CHECK(summary.has_value());
    return *summary;
}

// p's provenance where nothing owns it: offset, array bounds as ghosts 1 to 3.
Provenance provenance_of_p() {
    return Provenance{PointerVar{0}, RegionVar{0}, Generation{0}, var(1), var(2), var(3), 1};
}

Footprint one_of_p() {
    return Footprint{RegionVar{0}, Generation{0}, var(1), resource::plus(var(1), z(1))};
}

} // namespace

// SPEC: MEM-030
CPPL_TEST(a_readable_precondition_is_a_share_of_initialized_objects_the_caller_supplies) {
    const resource::Summary summary = lowered(contract({clause(Kind::Readable, {kP})}));
    // As inference states the same requirement, atom by atom (MEM-033).
    resource::ResourceState expected;
    expected.provenance = {provenance_of_p()};
    expected.chunks = {Chunk{one_of_p(), Fraction{1, 1}, ObjectState::Initialized, Version{0}}};
    CPPL_CHECK(resource::same_atoms(summary.pre, expected));
    CPPL_CHECK(summary.ghost_parameters == std::vector<kernel::Type>(3, kZ));
    CPPL_CHECK(summary.logical_parameters == std::vector<kernel::Type>{kZ});
    CPPL_CHECK(summary.pointer_parameters == 2);
    CPPL_CHECK(summary.regions == 1);
    CPPL_CHECK(summary.fresh_regions == 0);
    CPPL_CHECK(summary.pointer_results == 0);
    CPPL_CHECK(summary.logical_results.empty());
    // Taken and not given back.
    CPPL_CHECK(summary.normal.state.chunks.empty());
    CPPL_CHECK(summary.origin == resource::SummaryOrigin::Checked);
    CPPL_CHECK(!summary.exceptional.has_value());

    // `writable(q, n)`: the whole of n live elements of four leaves each.
    const resource::Summary range = lowered(contract({clause(Kind::Writable, {kQ}, {var(0)})}));
    CPPL_CHECK(range.pre.chunks.size() == 1);
    const Chunk& chunk = range.pre.chunks.front();
    CPPL_CHECK(chunk.permission.is_whole());
    CPPL_CHECK(chunk.state == ObjectState::Indeterminate);
    CPPL_CHECK(chunk.footprint ==
               (Footprint{RegionVar{0}, Generation{0}, var(1), resource::plus(var(1), resource::times(var(0), z(4)))}));
    CPPL_CHECK(range.pre.provenance.size() == 1);
    CPPL_CHECK(range.pre.provenance.front().pointer == PointerVar{1});
    CPPL_CHECK(range.pre.provenance.front().stride == 4);
}

// SPEC: MEM-030, MEM-032
CPPL_TEST(ownership_is_consumed_unless_the_postcondition_states_it_again) {
    const resource::Summary consumed = lowered(contract({clause(Kind::Owns, {kP})}));
    CPPL_CHECK(consumed.pre.releases == (std::vector{ReleaseToken{RegionVar{0}, ReleaseForm::Unspecified, {}}}));
    // An owned pointer designates its region's first leaf; it grants no chunk.
    CPPL_CHECK(consumed.pre.provenance.size() == 1);
    CPPL_CHECK(consumed.pre.provenance.front().offset == z(0));
    CPPL_CHECK(consumed.ghost_parameters.size() == 2);
    CPPL_CHECK(consumed.pre.chunks.empty());
    CPPL_CHECK(consumed.normal.state.releases.empty());

    const resource::Summary retained = lowered(contract({clause(Kind::Owns, {kP})}, {clause(Kind::Owns, {kP})}));
    CPPL_CHECK(retained.normal.state.releases == retained.pre.releases);

    // Authority handed back through the returned pointer, which borrows from
    // the owned one: one region, one token.
    const resource::Summary handed = lowered(contract(
        {clause(Kind::Owns, {kP})}, {clause(Kind::Borrows, {kResult, kP}), clause(Kind::Owns, {kResult})}, true));
    CPPL_CHECK(handed.normal.state.releases.size() == 1);
    CPPL_CHECK(handed.fresh_regions == 0);
}

// SPEC: MEM-030, MEM-032
CPPL_TEST(a_postcondition_never_mints_authority) {
    CPPL_CHECK(refusal(contract({}, {clause(Kind::Owns, {kP})})).find("never mints") != std::string::npos);
    CPPL_CHECK(refused_by(contract({}, {clause(Kind::Owns, {kP})}), "MEM-030"));
    CPPL_CHECK(refused_by(contract({clause(Kind::Owns, {kQ})}, {clause(Kind::Owns, {kP})}), "MEM-030"));
    // A fresh allocation's authority has a form no outcome carries yet.
    CPPL_CHECK(refused_by(contract({}, {clause(Kind::Owns, {kResult})}, true), "MEM-030"));
}

// SPEC: MEM-029
CPPL_TEST(clauses_never_state_more_than_the_whole_of_an_object) {
    CPPL_CHECK(refused_by(contract({clause(Kind::Writable, {kP}), clause(Kind::Writable, {kP})}), "MEM-029"));
    CPPL_CHECK(refused_by(contract({clause(Kind::Owns, {kP}), clause(Kind::Owns, {kP})}), "MEM-029"));
    CPPL_CHECK(refused_by(contract({clause(Kind::Readable, {kP}), clause(Kind::Writable, {kP}, {var(0)})}), "MEM-029"));
    CPPL_CHECK(
        refused_by(contract({clause(Kind::Readable, {kP}), clause(Kind::Readable, {kP}), clause(Kind::Readable, {kP})}),
                   "MEM-029"));
    // Two pointers stated to alias are one object.
    CPPL_CHECK(refused_by(
        contract({clause(Kind::Aliases, {kP, kQ}), clause(Kind::Writable, {kP}), clause(Kind::Writable, {kQ})}),
        "MEM-029"));
    CPPL_CHECK(refused_by(
        contract({clause(Kind::Writable, {kP})}, {clause(Kind::Writable, {kP}), clause(Kind::Writable, {kP})}),
        "MEM-029"));
    // Shared reads may repeat; two pointers not stated to alias are two objects.
    const resource::Summary shared = lowered(contract({clause(Kind::Readable, {kP}), clause(Kind::Readable, {kP})}));
    CPPL_CHECK(shared.pre.chunks.size() == 2);
    const resource::Summary two = lowered(contract({clause(Kind::Writable, {kP}), clause(Kind::Writable, {kQ})}));
    CPPL_CHECK(two.regions == 2);
    CPPL_CHECK(two.pre.chunks.size() == 2);
}

// SPEC: MEM-030
CPPL_TEST(observations_transfer_nothing_and_grant_nothing) {
    const resource::Summary alive = lowered(contract({clause(Kind::Alive, {kP})}));
    CPPL_CHECK(alive.live == std::vector{one_of_p()});
    CPPL_CHECK(alive.pre.chunks.empty());
    CPPL_CHECK(alive.pre.releases.empty());
    CPPL_CHECK(alive.normal.state.chunks.empty());

    const resource::Summary aliases = lowered(contract({clause(Kind::Aliases, {kP, kQ})}));
    CPPL_CHECK(aliases.regions == 1);
    CPPL_CHECK(aliases.pre.provenance.size() == 2);
    CPPL_CHECK(aliases.pre.provenance[1].region == RegionVar{0});
    CPPL_CHECK(aliases.preconditions == std::vector{resource::equal(var(1), var(4))});
    CPPL_CHECK(aliases.live.size() == 1);
    CPPL_CHECK(aliases.pre.chunks.empty());

    const resource::Summary disjoint = lowered(contract({clause(Kind::Disjoint, {kP, kQ}, {var(0), var(0)})}));
    CPPL_CHECK(disjoint.regions == 1);
    CPPL_CHECK(disjoint.preconditions.size() == 1);
    CPPL_CHECK(disjoint.pre.chunks.empty());
    CPPL_CHECK(disjoint.live.empty());

    // At return they have no outcome form in the calculus, which the refusal
    // names by the version certificates bind.
    CPPL_CHECK(refused_by(contract({}, {clause(Kind::Alive, {kP})}), "MEM-030"));
    CPPL_CHECK(refusal(contract({}, {clause(Kind::Alive, {kP})})).find(resource::kResourceCalculusVersion) !=
               std::string::npos);
    CPPL_CHECK(refused_by(contract({}, {clause(Kind::Aliases, {kP, kQ})}), "MEM-030"));
    CPPL_CHECK(refused_by(contract({}, {clause(Kind::Disjoint, {kP, kQ}, {var(0), var(0)})}), "MEM-030"));
    CPPL_CHECK(refused_by(contract({}, {clause(Kind::Disjoint, {kResult, kP}, {var(0), var(0)})}, true), "MEM-030"));
    const resource::Summary kept = lowered(contract({clause(Kind::Disjoint, {kP, kQ}, {var(0), var(0)})},
                                                    {clause(Kind::Disjoint, {kP, kQ}, {var(0), var(0)})}));
    CPPL_CHECK(kept.normal.facts.size() == 1);
}

// SPEC: MEM-027, MEM-030
CPPL_TEST(borrows_puts_the_returned_pointer_in_its_source_region) {
    const resource::Summary summary =
        lowered(contract({clause(Kind::Readable, {kP})},
                         {clause(Kind::Borrows, {kResult, kP}), clause(Kind::Readable, {kResult})}, true));
    CPPL_CHECK(summary.pointer_results == 1);
    CPPL_CHECK(summary.fresh_regions == 0);
    // The returned pointer's offset and bounds follow n and the three ghosts.
    CPPL_CHECK(summary.logical_results == std::vector<kernel::Type>(3, kZ));
    CPPL_CHECK(summary.normal.state.provenance.size() == 1);
    const Provenance& returned = summary.normal.state.provenance.front();
    CPPL_CHECK(returned.pointer == PointerVar{2});
    CPPL_CHECK(returned.region == RegionVar{0});
    CPPL_CHECK(returned.generation == Generation{0});
    CPPL_CHECK(returned.offset == var(4));
    CPPL_CHECK(returned.object_lo == var(5));
    CPPL_CHECK(returned.object_hi == var(6));
    // It grants nothing of itself: the share is the one the clause states.
    CPPL_CHECK(summary.normal.state.chunks.size() == 1);
    CPPL_CHECK(summary.normal.state.releases.empty());

    CPPL_CHECK(refused_by(contract({clause(Kind::Borrows, {kResult, kP})}, {}, true), "MEM-027"));
    CPPL_CHECK(refused_by(contract({}, {clause(Kind::Borrows, {kP, kResult})}, true), "MEM-027"));
    CPPL_CHECK(refused_by(contract({}, {clause(Kind::Borrows, {kResult, kP})}), "MEM-027"));
    CPPL_CHECK(refused_by(contract({clause(Kind::Readable, {kResult})}, {}, true), "MEM-027"));
    CPPL_CHECK(refused_by(contract({clause(Kind::Readable, {ResourcePointer{false, 2}})}), "MEM-027"));
    CPPL_CHECK(refused_by(contract({clause(Kind::Disjoint, {kP, kQ}, {var(0)})}), "MEM-027"));
}

// SPEC: MEM-019, MEM-030
CPPL_TEST(a_returned_pointer_nothing_ties_to_a_parameter_is_storage_the_call_creates) {
    const resource::Summary summary = lowered(contract({}, {clause(Kind::Writable, {kResult})}, true));
    CPPL_CHECK(summary.regions == 0);
    CPPL_CHECK(summary.fresh_regions == 1);
    CPPL_CHECK(summary.normal.state.chunks.size() == 1);
    CPPL_CHECK(summary.normal.state.chunks.front().footprint.region == RegionVar{0});
    CPPL_CHECK(summary.normal.state.provenance.front().offset == var(1));
    CPPL_CHECK(summary.pre.provenance.empty());
    CPPL_CHECK(summary.ghost_parameters.empty());
}

// SPEC: MEM-031
CPPL_TEST(the_guarded_capability_is_one_guarded_resource_of_its_pointer) {
    const resource::Summary summary = lowered(contract({guarded(Kind::Readable, kP)}));
    CPPL_CHECK(summary.pre.guarded.size() == 1);
    const resource::Guarded& held = summary.pre.guarded.front();
    CPPL_CHECK(held.pointer == PointerVar{0});
    CPPL_CHECK(held.provenance == provenance_of_p());
    CPPL_CHECK(held.chunks == (std::vector{Chunk{one_of_p(), Fraction{1, 1}, ObjectState::Initialized, Version{0}}}));
    // Nothing is required outright: a null argument meets it.
    CPPL_CHECK(summary.pre.provenance.empty());
    CPPL_CHECK(summary.pre.chunks.empty());
    CPPL_CHECK(lowered(contract({guarded(Kind::Writable, kP)})).pre.guarded.front().chunks.front().permission ==
               Fraction::whole());

    CPPL_CHECK(refused_by(contract({clause(Kind::Readable, {kP}, {var(0)}, true)}), "MEM-031"));
    CPPL_CHECK(refused_by(contract({guarded(Kind::Owns, kP)}), "MEM-031"));
    CPPL_CHECK(refused_by(contract({guarded(Kind::Alive, kP)}), "MEM-031"));
    CPPL_CHECK(refused_by(contract({}, {guarded(Kind::Readable, kP)}), "MEM-031"));
    CPPL_CHECK(refused_by(contract({guarded(Kind::Writable, kP), guarded(Kind::Writable, kP)}), "MEM-029"));
}

// SPEC: MEM-019, MEM-059
CPPL_TEST(the_value_returned_is_numbered_after_the_ghost_parameters) {
    obligations::ResourceContract stated = contract({clause(Kind::Readable, {kP})});
    stated.logical_result = kZ;
    stated.predicates = {kernel::Proposition::equality(kZ, var(0), z(1))};
    stated.guarantees = {kernel::Proposition::equality(kZ, var(1), var(0))};
    const resource::Summary summary = lowered(stated);
    CPPL_CHECK(summary.logical_results == std::vector{kZ});
    // The predicates, then what the capability covers lying within p's
    // object (MEM-059).
    CPPL_CHECK(summary.preconditions == (std::vector{stated.predicates.front(), resource::at_most(var(2), var(1)),
                                                     resource::at_most(resource::plus(var(1), z(1)), var(3))}));
    CPPL_CHECK(summary.normal.facts == std::vector{kernel::Proposition::equality(kZ, var(4), var(0))});
}

// SPEC: MEM-010, MEM-033
CPPL_TEST(versions_are_numbered_alike_whatever_the_order_of_the_clauses) {
    const resource::Summary first =
        lowered(contract({clause(Kind::Readable, {kP}), clause(Kind::Writable, {kQ})}, {clause(Kind::Readable, {kP})}));
    const resource::Summary second =
        lowered(contract({clause(Kind::Writable, {kQ}), clause(Kind::Readable, {kP})}, {clause(Kind::Readable, {kP})}));
    CPPL_CHECK(first == second);
    CPPL_CHECK(resource::same_atoms(first.pre, second.pre));
    // A share handed back is the contents it took: no one could write them.
    CPPL_CHECK(first.normal.state.chunks.size() == 1);
    CPPL_CHECK(first.normal.state.chunks.front().version == first.pre.chunks.front().version);
    // The whole handed back may have been written: another version.
    const resource::Summary written = lowered(contract({clause(Kind::Writable, {kP})}, {clause(Kind::Writable, {kP})}));
    CPPL_CHECK(written.normal.state.chunks.front().version != written.pre.chunks.front().version);
    const resource::Summary resized =
        lowered(contract({clause(Kind::Readable, {kP})}, {clause(Kind::Readable, {kP}, {var(0)})}));
    CPPL_CHECK(resized.normal.state.chunks.front().version != resized.pre.chunks.front().version);
}

namespace {

// A caller holding argument 5, which designates element 10 of region 3 at
// generation 2, an array of 8 one-leaf elements, and the whole of that element.
resource::ResourceState caller_holding(ObjectState state = ObjectState::Initialized,
                                       Fraction permission = Fraction::whole()) {
    resource::ResourceState caller;
    caller.provenance = {Provenance{PointerVar{5}, RegionVar{3}, Generation{2}, var(10), z(0), z(8), 1}};
    caller.chunks = {Chunk{Footprint{RegionVar{3}, Generation{2}, var(10), resource::plus(var(10), z(1))}, permission,
                           state, Version{7}}};
    return caller;
}

obligations::CallSite call_site() {
    return obligations::CallSite{{PointerVar{5}, PointerVar{6}}, {var(11)}, 9, 20, {}};
}

std::string call_refusal(const resource::Summary& callee, const resource::ResourceState& caller) {
    const auto made = obligations::instantiate_call(callee, caller, call_site());
    return made.has_value() ? std::string{} : made.error().rule + ": " + made.error().message;
}

} // namespace

// SPEC: MEM-019, MEM-032
CPPL_TEST(a_call_binds_the_summary_to_what_the_caller_holds) {
    const resource::Summary callee =
        lowered(contract({clause(Kind::Readable, {kP})}, {clause(Kind::Readable, {kP}), clause(Kind::Writable, {kQ})}));
    resource::ResourceState caller = caller_holding();
    caller.provenance.push_back(Provenance{PointerVar{6}, RegionVar{4}, Generation{0}, z(0), z(0), z(1), 4});
    const auto made = obligations::instantiate_call(callee, caller, call_site());
    CPPL_CHECK(made.has_value());
    CPPL_CHECK(made->regions == (std::vector{RegionVar{3}, RegionVar{4}}));
    CPPL_CHECK(made->generations == (std::vector{Generation{2}, Generation{0}}));
    CPPL_CHECK(made->logical == (std::vector{var(10), z(0), z(8), z(0), z(0), z(1)}));
    // The share's version is the caller's; the outcome's whole is fresh.
    CPPL_CHECK(made->versions == (std::vector{Version{7}, Version{20}}));
    CPPL_CHECK(made->fresh.empty());

    // A sized requirement is instantiated with the call's own count.
    const resource::Summary sized = lowered(contract({clause(Kind::Readable, {kP}, {var(0)})}));
    resource::ResourceState range = caller_holding();
    range.chunks.front().footprint.hi = resource::plus(var(10), var(11));
    CPPL_CHECK(obligations::instantiate_call(sized, range, call_site()).has_value());
}

// SPEC: MEM-032
CPPL_TEST(a_requirement_is_met_only_by_what_the_caller_holds) {
    const resource::Summary reads = lowered(contract({clause(Kind::Readable, {kP})}));
    const resource::Summary writes = lowered(contract({clause(Kind::Writable, {kP})}));
    resource::ResourceState nothing = caller_holding();
    nothing.chunks.clear();
    CPPL_CHECK(call_refusal(reads, nothing).starts_with("MEM-032"));
    CPPL_CHECK(call_refusal(reads, nothing).find("MSP-009") != std::string::npos);
    resource::ResourceState unknown = caller_holding();
    unknown.provenance.clear();
    CPPL_CHECK(call_refusal(reads, unknown).starts_with("MEM-032"));
    // A share never meets the whole; indeterminate objects never meet a read.
    CPPL_CHECK(call_refusal(writes, caller_holding(ObjectState::Initialized, Fraction{1, 1})).starts_with("MEM-032"));
    CPPL_CHECK(call_refusal(reads, caller_holding(ObjectState::Indeterminate)).starts_with("MEM-032"));
    CPPL_CHECK(call_refusal(writes, caller_holding(ObjectState::Indeterminate)).empty());
    CPPL_CHECK(call_refusal(reads, caller_holding(ObjectState::Absent)).starts_with("MEM-032"));
    // Storage reused at the address: the pointer was formed for generation 1,
    // and what the caller holds there is generation 2's.
    resource::ResourceState reused = caller_holding();
    reused.provenance.front().generation = Generation{1};
    CPPL_CHECK(call_refusal(reads, reused).starts_with("MEM-032"));
    // `alive` needs live objects held, and takes none of them.
    const resource::Summary observes = lowered(contract({clause(Kind::Alive, {kP})}));
    CPPL_CHECK(call_refusal(observes, caller_holding(ObjectState::Indeterminate)).empty());
    CPPL_CHECK(call_refusal(observes, caller_holding(ObjectState::Absent)).starts_with("MEM-030"));
}

// SPEC: MEM-030
CPPL_TEST(one_allocation_in_the_contract_is_one_allocation_at_the_call) {
    const resource::Summary callee = lowered(contract({clause(Kind::Disjoint, {kP, kQ}, {var(0), var(0)})}));
    resource::ResourceState two = caller_holding();
    two.provenance.push_back(Provenance{PointerVar{6}, RegionVar{4}, Generation{2}, z(0), z(0), z(1), 4});
    CPPL_CHECK(call_refusal(callee, two).starts_with("MEM-030"));
    resource::ResourceState one = caller_holding();
    one.provenance.push_back(Provenance{PointerVar{6}, RegionVar{3}, Generation{2}, var(12), z(0), z(2), 4});
    CPPL_CHECK(call_refusal(callee, one).empty());
}

// SPEC: MEM-031
CPPL_TEST(a_guarded_requirement_is_met_by_a_null_argument_or_by_a_capability) {
    const resource::Summary callee = lowered(contract({guarded(Kind::Readable, kP)}));
    resource::ResourceState null;
    null.null = {PointerVar{5}};
    const auto opened_nothing = obligations::instantiate_call(callee, null, call_site());
    CPPL_CHECK(opened_nothing.has_value());
    // Its region stands for storage the caller does not have, its version for
    // contents it holds nowhere.
    CPPL_CHECK(opened_nothing->regions == std::vector{RegionVar{9}});
    CPPL_CHECK(opened_nothing->versions == std::vector{Version{20}});

    const auto held = obligations::instantiate_call(callee, caller_holding(), call_site());
    CPPL_CHECK(held.has_value());
    CPPL_CHECK(held->versions == std::vector{Version{7}});

    // What the caller holds only under a test meets only a guarded requirement.
    resource::ResourceState tested;
    const resource::ResourceState outright = caller_holding();
    tested.guarded = {resource::Guarded{PointerVar{5}, outright.provenance.front(), outright.chunks, {}, {}}};
    CPPL_CHECK(call_refusal(callee, tested).empty());
    CPPL_CHECK(call_refusal(lowered(contract({clause(Kind::Readable, {kP})})), tested).starts_with("MEM-032"));
    // Unknown to be null, and nothing held: refused.
    CPPL_CHECK(call_refusal(callee, resource::ResourceState{}).starts_with("MEM-032"));
}

// SPEC: MEM-019
CPPL_TEST(fresh_regions_and_versions_are_numbered_from_the_call_site) {
    const resource::Summary callee = lowered(contract({}, {clause(Kind::Writable, {kResult})}, true));
    const auto made = obligations::instantiate_call(callee, resource::ResourceState{}, call_site());
    CPPL_CHECK(made.has_value());
    CPPL_CHECK(made->fresh == std::vector{RegionVar{9}});
    CPPL_CHECK(made->regions.empty());
    CPPL_CHECK(made->versions == std::vector{Version{20}});
    obligations::CallSite short_call = call_site();
    short_call.arguments.pop_back();
    CPPL_CHECK(!obligations::instantiate_call(callee, resource::ResourceState{}, short_call).has_value());
}

CPPL_TEST(substitution_replaces_each_variable_and_folds_as_the_rules_do) {
    const std::vector<kernel::Term> values{z(3), var(9)};
    CPPL_CHECK(obligations::substitute(resource::plus(var(0), var(1)), values) == resource::plus(z(3), var(9)));
    CPPL_CHECK(obligations::substitute(resource::plus(var(0), z(1)), values) == z(4));
    CPPL_CHECK(obligations::substitute(resource::times(var(1), var(0)), values) == resource::times(var(9), z(3)));
    CPPL_CHECK(!obligations::substitute(var(2), values).has_value());
}
