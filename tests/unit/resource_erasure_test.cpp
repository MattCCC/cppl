// Ghost parameters have no value at run time (SPEC.md MEM-019, MEM-020;
// formal/rocq/ResourceErasure.v `op_ghost_free`).
//
// A caller binds a callee's ghost parameters in its instantiation alone, and
// a call passes only the logical arguments. So the resource checker refuses
// every term the execution evaluates that mentions one -- an assignment's
// value, a branch's condition, an acquisition's leaves, an offset's index, a
// call's arguments, a return's results -- by MEM-020, and accepts a ghost
// wherever it is logical only: in a contract's facts, a footprint's bounds, a
// provenance, a proposition owed and a call's instantiation.
//
// Each refused certificate is the one a producer would make if the ghost had
// a value (`produce_erased`): the checker derives every other proof of it
// again and accepts it, so only the rule tested refuses it.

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
#include "resource_erasure_support.hpp"

#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;

using resource_erasure::Instantiations;
using resource_erasure::kGhost;
using resource_erasure::kZ;
using resource_erasure::normal;
using resource_erasure::var;

const std::string kDigest(64, 'a');

struct Document {
    kernel::Context definitions;
    resource::Certificate certificate;
    std::vector<resource::EvidenceEntry> obligations;
    resource_erasure::Producer producer{certificate, definitions, obligations, {}};

    Document() {
        certificate.binding =
            resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                              std::string(kernel::kFormalCoreVersion), "c++23 x86_64", kDigest};
    }

    bool produce(const resource::Function& function, const Instantiations& instantiations = {}) {
        if (producer.produce(function, instantiations)) {
            return true;
        }
        std::cerr << "     not produced: " << producer.refusal << '\n';
        return false;
    }

    bool produce_erased(const resource::Function& function, const Instantiations& instantiations = {}) {
        if (producer.produce_erased(function, instantiations)) {
            return true;
        }
        std::cerr << "     not produced with the ghosts as parameters: " << producer.refusal << '\n';
        return false;
    }

    resource::Verdict check() const {
        resource::Evidence evidence;
        evidence.digest = kDigest;
        evidence.context = &definitions;
        evidence.obligations = obligations;
        return resource::check(certificate, evidence);
    }
};

bool checked(const resource::Verdict& verdict) {
    if (verdict.assurance == resource::Assurance::Checked && verdict.assumptions.empty()) {
        return true;
    }
    std::cerr << "     not checked: " << verdict.refusal << '\n';
    return false;
}

bool refused_by(const resource::Verdict& verdict, std::string_view rule, std::string_view says) {
    if (verdict.assurance == resource::Assurance::Rejected && verdict.refusal.find(rule) != std::string::npos &&
        verdict.refusal.find(says) != std::string::npos) {
        return true;
    }
    std::cerr << "     refused otherwise: " << verdict.refusal << '\n';
    return false;
}

// ---------------------------------------------------------------------------
// The counterexample: g has no logical parameter and one ghost k, and returns
// it with the outcome fact `result == k`. Its caller h binds k := 1, so its
// context says the result x is 1, and it offsets a one-leaf object by x - 1
// and reads there. At run time g has no k to read: x is not 1, and h's access
// leaves the object.

resource::Function ghost_reader() {
    resource::Function function;
    function.contract.symbol = "c:@F@g#";
    function.contract.implementation = "sha256:g";
    function.contract.ghost_parameters = {kZ};
    function.contract.logical_results = {kZ};
    function.contract.normal.facts = {kernel::Proposition::equality(kZ, var(1), var(0))};
    function.logical = {kZ, kZ, kZ};
    function.nodes.push_back(
        resource::Node{resource::Assign{resource::LogicalVar{1}, var(0), resource::LogicalVar{2}}, {normal(1)}});
    function.nodes.push_back(resource::Node{resource::Return{{var(1)}, {}}, {}});
    return function;
}

resource::Function reads_where_the_ghost_says() {
    const resource::Function callee = ghost_reader();
    resource::Function function;
    function.contract.symbol = "c:@F@h#";
    function.contract.implementation = "sha256:h";
    function.logical = {kZ, kZ, kZ, kZ};
    function.pointers = 3;
    function.regions = 1;
    function.versions = 3;
    function.callees = {resource::Callee{callee.contract.symbol, callee.contract.implementation}};
    resource::Acquire acquire;
    acquire.result = resource::PointerVar{0};
    acquire.region = resource::RegionVar{0};
    acquire.leaves = resource::integer(1);
    function.nodes.push_back(resource::Node{acquire, {normal(1)}});
    function.nodes.push_back(resource::Node{resource::Begin{resource::PointerVar{1}, resource::PointerVar{0}, 1, 1,
                                                            resource::ObjectState::Initialized, resource::Version{1}},
                                            {normal(2)}});
    resource::Call call;
    call.logical_results = {resource::LogicalVar{0}};
    call.saved = {resource::LogicalVar{1}};
    function.nodes.push_back(resource::Node{call, {normal(3)}});
    function.nodes.push_back(resource::Node{resource::Offset{resource::PointerVar{2}, resource::PointerVar{1},
                                                             resource::plus(var(0), resource::integer(-1))},
                                            {normal(4)}});
    function.nodes.push_back(resource::Node{resource::Read{resource::LogicalVar{2}, resource::LogicalVar{3},
                                                           resource::PointerVar{2}, 1, resource::Version{1}},
                                            {normal(5)}});
    function.nodes.push_back(
        resource::Node{resource::End{resource::PointerVar{1}, 1, resource::Version{2}}, {normal(6)}});
    function.nodes.push_back(
        resource::Node{resource::Release{resource::PointerVar{0}, resource::ReleaseForm::ScopeEnd, {}}, {normal(7)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

} // namespace

// SPEC: MEM-019, MEM-020
CPPL_TEST(a_callee_that_returns_its_ghost_is_refused_at_its_assignment) {
    Document document;
    CPPL_CHECK(document.produce_erased(ghost_reader()));
    resource::Instantiation one;
    one.logical = {resource::integer(1)};
    // The caller's own rules accept what it does with the fact.
    CPPL_CHECK(document.produce(reads_where_the_ghost_says(), {{2, one}}));
    CPPL_CHECK(refused_by(document.check(), "MEM-020", "node 0's value mentions ghost parameter 0 of c:@F@g#"));
}

// SPEC: MEM-020
CPPL_TEST(each_term_the_execution_evaluates_is_refused_where_it_mentions_a_ghost) {
    struct Site {
        std::string_view says;
        void (*change)(resource::Function&);
    };
    const std::vector<Site> sites = {
        {"node 0's value",
         [](resource::Function& function) {
             std::get<resource::Assign>(function.nodes[0].operation).value = resource::plus(var(kGhost), var(0));
         }},
        {"node 1's condition",
         [](resource::Function& function) {
             std::get<resource::Branch>(function.nodes[1].operation).condition = resource::below(var(kGhost), var(2));
         }},
        {"node 2's leaves",
         [](resource::Function& function) {
             std::get<resource::Acquire>(function.nodes[2].operation).leaves = var(kGhost);
         }},
        {"node 3's index",
         [](resource::Function& function) {
             std::get<resource::Offset>(function.nodes[3].operation).index = var(kGhost);
         }},
        {"an argument of c:@F@id#I#",
         [](resource::Function& function) {
             std::get<resource::Call>(function.nodes[4].operation).logical = {var(kGhost)};
         }},
        {"a return's result",
         [](resource::Function& function) {
             std::get<resource::Return>(function.nodes[6].operation).logical_results = {var(kGhost)};
         }},
        {"a return's result",
         [](resource::Function& function) {
             std::get<resource::Return>(function.nodes[7].operation).logical_results = {
                 resource::plus(var(2), var(kGhost))};
         }},
    };
    for (const auto& site : sites) {
        resource::Function function = resource_erasure::ghosted();
        site.change(function);
        Document document;
        CPPL_CHECK(document.produce(resource_erasure::identity()));
        CPPL_CHECK(document.produce_erased(function, resource_erasure::ghosted_calls()));
        CPPL_CHECK(refused_by(document.check(), "MEM-020", site.says));
    }
}

// The same programs over the logical parameter alone, with the ghost in the
// contract's precondition, are checked.
// SPEC: MEM-019, MEM-020
CPPL_TEST(a_ghost_in_a_contract_fact_is_accepted) {
    Document document;
    CPPL_CHECK(document.produce(resource_erasure::identity()));
    CPPL_CHECK(document.produce(resource_erasure::ghosted(), resource_erasure::ghosted_calls()));
    CPPL_CHECK(checked(document.check()));
}

// A ghost in a footprint's bound, a provenance, a precondition, the bounds an
// offset and a read owe, and a call's instantiation of the callee's ghost by
// the caller's.
// SPEC: MEM-019, MEM-020
CPPL_TEST(a_ghost_where_it_is_logical_only_is_accepted) {
    Document document;
    CPPL_CHECK(document.produce(resource_erasure::guarded_by_ghost()));
    CPPL_CHECK(document.produce(resource_erasure::passes_its_ghost(), resource_erasure::passes_its_ghost_calls()));
    CPPL_CHECK(!document.obligations.empty());
    CPPL_CHECK(checked(document.check()));
}

// A ghost in the instantiation is checked like any argument there, but a
// runtime argument never takes one: the same call with the ghost passed as a
// logical argument of a callee that takes one is refused.
// SPEC: MEM-019, MEM-020
CPPL_TEST(a_ghost_passed_as_a_runtime_argument_is_refused) {
    resource::Function function = resource_erasure::ghosted();
    function.nodes[0].operation = resource::Assign{resource::LogicalVar{2}, var(0), resource::LogicalVar{3}};
    std::get<resource::Call>(function.nodes[4].operation).logical = {resource::plus(var(2), var(kGhost))};
    Document document;
    CPPL_CHECK(document.produce(resource_erasure::identity()));
    CPPL_CHECK(document.produce_erased(function, resource_erasure::ghosted_calls()));
    CPPL_CHECK(refused_by(document.check(), "MEM-020", "an argument of c:@F@id#I# mentions ghost parameter 1"));
}
