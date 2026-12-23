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
//
// The last tests are of the other rule about the values an execution has
// (MEM-020): an old value is saved in a variable of its own type, so that
// every variable holds a value of its type, which is all a closure speaks of
// (formal/rocq/ResourceCheckScope.v `same_type`).

#include "cppl/kernel/box.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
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
#include "resource_erasure_support.hpp"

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

    // The checker's own derivation, which the producer follows, refuses it.
    bool does_not_produce(const resource::Function& function, const Instantiations& instantiations,
                          std::string_view rule, std::string_view says) {
        if (producer.produce(function, instantiations)) {
            std::cerr << "     produced, and "
                      << (check().assurance == resource::Assurance::Checked ? "checked" : "refused") << '\n';
            return false;
        }
        if (producer.refusal.find(rule) != std::string::npos && producer.refusal.find(says) != std::string::npos) {
            return true;
        }
        std::cerr << "     not produced otherwise: " << producer.refusal << '\n';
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

const kernel::Type kByte{kernel::IntType{8, kernel::Signedness::Unsigned}};

kernel::Proposition above_one(std::uint32_t index) {
    return resource::below(resource::integer(1),
                           kernel::Term::primitive(kernel::PrimOp::Convert, kernel::kMathInteger, {var(index)}));
}

// A byte n and a pointer p that designates nothing:
//   0 if (1 < n) else 4     3 terminate
//   1 n := 0                4 return
//   2 write through p
// The old value of n is saved in a variable of type `saved`. The certificate
// says, by evidence obligation 0, that control never leaves node 1, so node 2
// may state that it holds a leaf nothing acquired.
resource::FunctionCertificate writes_after_saving(const kernel::Type& saved) {
    resource::Function function;
    function.contract.symbol = "c:@F@saves#";
    function.contract.implementation = "sha256:saves";
    function.logical = {kByte, saved};
    function.pointers = 1;
    function.regions = 1;
    function.versions = 2;
    function.nodes = {
        resource::Node{resource::Branch{above_one(0)},
                       {resource::Edge{resource::EdgeKind::True, 1}, resource::Edge{resource::EdgeKind::False, 4}}},
        resource::Node{resource::Assign{resource::LogicalVar{0}, kernel::Term::literal(kByte.integer_type(), 0),
                                        resource::LogicalVar{1}},
                       {normal(2)}},
        resource::Node{resource::Write{resource::PointerVar{0}, 1, resource::Version{1}}, {normal(3)}},
        resource::Node{resource::Terminate{}, {}},
        resource::Node{resource::Return{}, {}},
    };
    resource::NodeState owned;
    owned.resources.chunks = {resource::Chunk{resource::Footprint{resource::RegionVar{0}, resource::Generation{0},
                                                                  resource::integer(0), resource::integer(1)},
                                              resource::Fraction::whole(), resource::ObjectState::Initialized,
                                              resource::Version{0}}};
    owned.resources.provenance = {resource::Provenance{resource::PointerVar{0}, resource::RegionVar{0},
                                                       resource::Generation{0}, resource::integer(0),
                                                       resource::integer(0), resource::integer(1), 1}};
    resource::NodeState written = owned;
    written.resources.chunks.front().version = resource::Version{1};
    const auto holding = [](resource::NodeState input, std::optional<std::uint32_t> chunk) {
        return resource::NodeProof{std::move(input), {}, chunk, std::nullopt};
    };
    return resource::FunctionCertificate{
        std::move(function),
        {holding({}, std::nullopt), holding(resource::NodeState{{above_one(0)}, {}}, std::nullopt), holding(owned, 0),
         holding(written, std::nullopt), holding({}, std::nullopt)},
        {resource::EdgeProof{0, 0, false, {}, {}}, resource::EdgeProof{0, 1, false, {}, {}},
         resource::EdgeProof{1, 0, true, {}, {resource::FromEvidence{0}}}, resource::EdgeProof{2, 0, false, {}, {}}}};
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

// An assignment, a read and a call's result each save the value they replace
// in a variable of its type, and are refused where that variable is of
// another.
// SPEC: MEM-017, MEM-019, MEM-020
CPPL_TEST(an_old_value_is_saved_in_a_variable_of_its_type) {
    struct Site {
        resource::Function function;
        Instantiations instantiations;
        std::uint32_t saved;
        std::string_view says;
    };
    const std::vector<Site> sites = {
        {resource_erasure::ghosted(), resource_erasure::ghosted_calls(), 3,
         "node 0: saves the old value in a variable of another type"},
        {resource_erasure::guarded_by_ghost(), {}, 2, "node 1: saves the old value in a variable of another type"},
        {resource_erasure::ghosted(), resource_erasure::ghosted_calls(), 5,
         "a call of c:@F@id#I#: saves a result's old value in a variable of another type"},
    };
    for (const auto& site : sites) {
        Document accepted;
        CPPL_CHECK(accepted.produce(resource_erasure::identity()));
        CPPL_CHECK(accepted.produce(site.function, site.instantiations));
        CPPL_CHECK(checked(accepted.check()));

        resource::Function retyped = site.function;
        retyped.logical[site.saved] = kByte;
        Document refused;
        CPPL_CHECK(refused.produce(resource_erasure::identity()));
        CPPL_CHECK(refused.does_not_produce(retyped, site.instantiations, "MEM-020", site.says));
    }
}

// What the rule excludes. No boolean is above one, and the kernel proves it.
// So where the byte that the test found above one is saved in a boolean, a
// closure proves that control never reaches the write, which an execution
// reaches with 5 in n: the certificate would cover a write through a pointer
// that designates nothing.
// SPEC: MEM-017, MEM-020
CPPL_TEST(a_boolean_that_saves_a_byte_does_not_cover_a_write_the_execution_reaches) {
    Document document;
    document.certificate.functions = {writes_after_saving(kernel::Type{kernel::kBoolean})};
    const resource::Function& function = document.certificate.functions[0].program;
    const std::vector<kernel::Proposition> context = {
        above_one(1), kernel::Proposition::equality(kByte, var(0), kernel::Term::literal(kByte.integer_type(), 0))};
    // The boolean is at most one, its integer is at most it, and that is at
    // least two.
    const kernel::ArithmeticCertificate both{kernel::FarkasSum{{{1, 1}, {2, 1}, {4, 1}}}};
    kernel::ProofTerm proof = kernel::ProofTerm::linear_arithmetic(
        {kernel::ArithmeticFact{
            context[0], kernel::Box<kernel::ProofTerm>{kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{1})}}},
        both);
    proof = kernel::ProofTerm::implication_introduction(context[1], std::move(proof));
    proof = kernel::ProofTerm::implication_introduction(context[0], std::move(proof));
    for (const auto& type : function.logical) {
        proof = kernel::ProofTerm::forall_introduction(type, std::move(proof));
    }
    const kernel::Proposition closure = resource::closure(function, context, kernel::Proposition::falsity());
    const auto proven = kernel::check(document.definitions, closure, proof, kernel::CoreLimits{});
    CPPL_CHECK(proven.has_value());
    document.obligations = {resource::EvidenceEntry{closure, resource::EvidenceEntry::Status::Proven, {}}};
    CPPL_CHECK(refused_by(document.check(), "MEM-020", "node 1: saves the old value in a variable of another type"));
}
