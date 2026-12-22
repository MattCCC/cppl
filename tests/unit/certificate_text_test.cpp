// The text of a resource certificate, and its check against the evidence it
// binds (SPEC.md MEM-021; RFC 0031 MSP-048; TRUST.md 15.1).
//
// Every former a certificate holds is written and read back to the same bytes,
// and anything the writer would not have written is refused: another magic or
// version, another spelling, an unknown tag, a number out of its field, a
// truncation anywhere, a list or a nesting past its bound. Then a certificate
// is checked as cppl-recheck checks it: against evidence the kernel rechecked,
// as the kernel found it, and refused when that evidence is another's, was
// refused, or only assumes what the certificate rests on.

#include "cppl/artifact/certificate.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/models/catalog.hpp"
#include "cppl/resource/models/configuration.hpp"
#include "cppl/resource/models/summaries.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"

#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iostream>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace {

namespace artifact = cppl::artifact;
namespace kernel = cppl::kernel;
namespace resource = cppl::resource;
namespace models = cppl::resource::models;

using resource::EdgeKind;
using resource::ObjectState;
using resource::ReleaseForm;
using resource::StorageKind;

const kernel::Type kZ{kernel::kMathInteger};

kernel::Term var(std::uint32_t index) {
    return kernel::Term::variable(kernel::VarIndex{index});
}

resource::Footprint place(std::uint32_t region, kernel::Term lo, kernel::Term hi) {
    return resource::Footprint{resource::RegionVar{region}, resource::Generation{1}, std::move(lo), std::move(hi)};
}

resource::Provenance provenance(std::uint32_t pointer) {
    return resource::Provenance{resource::PointerVar{pointer},
                                resource::RegionVar{0},
                                resource::Generation{2},
                                var(0),
                                resource::integer(0),
                                resource::plus(var(0), resource::integer(4)),
                                3};
}

// A state holding one of every atom and fact.
resource::ResourceState every_atom() {
    resource::ResourceState state;
    state.chunks.push_back(resource::Chunk{place(0, resource::integer(0), var(1)), resource::Fraction{3, 2},
                                           ObjectState::Indeterminate, resource::Version{7}});
    state.releases.push_back(resource::ReleaseToken{resource::RegionVar{0}, ReleaseForm::Custom, "c:@F@give_back"});
    state.extents.push_back(resource::RegionExtent{resource::RegionVar{0}, var(1), StorageKind::ThreadLocal});
    resource::Guarded guarded{resource::PointerVar{2}, provenance(2), {}, {}, {}};
    guarded.chunks.push_back(resource::Chunk{place(1, resource::integer(-1), resource::integer(1)),
                                             resource::Fraction::whole(), ObjectState::Absent, resource::Version{0}});
    guarded.releases.push_back(resource::ReleaseToken{resource::RegionVar{1}, ReleaseForm::Unspecified, ""});
    guarded.extents.push_back(
        resource::RegionExtent{resource::RegionVar{1}, resource::integer(2), StorageKind::Dynamic});
    state.guarded.push_back(guarded);
    state.provenance.push_back(provenance(1));
    state.null = {resource::PointerVar{3}, resource::PointerVar{4}};
    // A leaf open with the pointer whose value it holds, one closed over what
    // it owns, and the authority of storage a leaf owned (MEM-070, MEM-071).
    state.releases.push_back(resource::ReleaseToken{resource::RegionVar{1}, ReleaseForm::Free, "", true});
    const resource::Chunk holder{place(2, var(0), resource::plus(var(0), resource::integer(1))),
                                 resource::Fraction::whole(), ObjectState::Initialized, resource::Version{5}};
    state.stored.push_back(resource::Stored{holder, resource::PointerVar{6}, resource::Nullness::Null, std::nullopt});
    state.stored.push_back(
        resource::Stored{holder, std::nullopt, resource::Nullness::MaybeNull,
                         resource::Ownership{6, 3, ObjectState::Indeterminate, ReleaseForm::Custom, "c:@F@give_back"}});
    return state;
}

resource::Summary summary(std::string symbol, resource::SummaryOrigin origin, bool throws) {
    resource::Summary made;
    made.symbol = std::move(symbol);
    made.implementation = "sha256:\x01\xff (bytes)";
    made.origin = origin;
    made.logical_parameters = {kZ, kernel::Type{kernel::IntType{32, kernel::Signedness::Unsigned}}};
    made.ghost_parameters = {kZ};
    made.pointer_parameters = 2;
    made.regions = 1;
    made.logical_results = {kZ};
    made.pointer_results = 1;
    made.fresh_regions = 1;
    made.pre = every_atom();
    made.preconditions = {resource::at_most(resource::integer(0), var(0))};
    made.live = {place(0, var(0), resource::plus(var(0), resource::integer(1)))};
    made.normal = resource::Outcome{every_atom(), {resource::equal(var(2), var(0)), kernel::Proposition::falsity()}};
    if (throws) {
        made.exceptional = resource::Outcome{};
    }
    return made;
}

// A certificate holding every former once at least; it means nothing, and is
// only read and written.
resource::Certificate every_former() {
    resource::Certificate certificate;
    certificate.binding =
        resource::Binding{"calculus", "kernel", "core", "abi=itanium;std=c++23", std::string(64, 'f')};
    certificate.imports.push_back(summary("c:@F@imported#", resource::SummaryOrigin::Imported, true));
    certificate.imports.push_back(summary("c:@F@asserted#", resource::SummaryOrigin::Asserted, false));

    resource::FunctionCertificate function;
    resource::Function& program = function.program;
    program.contract = summary("c:@F@every#", resource::SummaryOrigin::Checked, true);
    program.logical = {kZ, kZ, kZ};
    program.pointers = 9;
    program.regions = 4;
    program.versions = 12;
    program.callees = {resource::Callee{"c:@F@imported#", "sha256:2"}};
    const auto pointer = [](std::uint32_t value) {
        return resource::PointerVar{value};
    };
    const std::vector<resource::Operation> operations = {
        resource::Assign{resource::LogicalVar{1}, resource::plus(var(0), resource::integer(1)),
                         resource::LogicalVar{2}},
        resource::Branch{resource::below(var(0), var(1))},
        resource::TestNull{pointer(2)},
        resource::Acquire{pointer(3), resource::RegionVar{2}, StorageKind::Dynamic, ReleaseForm::Custom,
                          "c:@F@release#", var(1), 2, true},
        resource::Begin{pointer(4), pointer(3), 2, 2, ObjectState::Indeterminate, resource::Version{3}},
        resource::Read{resource::LogicalVar{1}, resource::LogicalVar{2}, pointer(4), 1, resource::Version{3}},
        resource::ReadPointer{pointer(5), pointer(4), resource::Version{3}},
        resource::Write{pointer(4), 1, resource::Version{4}},
        resource::End{pointer(4), 2, resource::Version{5}},
        resource::Release{pointer(3), ReleaseForm::DeleteArray, ""},
        resource::Launder{pointer(6), pointer(4), 1, 1},
        resource::Offset{pointer(7), pointer(4), resource::integer(-3)},
        resource::Member{pointer(8), pointer(4), 1, 1, 2},
        resource::Copy{pointer(5), pointer(4)},
        resource::Null{pointer(5)},
        resource::Call{0,
                       {var(0), var(1), var(2)},
                       {pointer(0), pointer(1)},
                       {resource::LogicalVar{1}},
                       {resource::LogicalVar{2}},
                       {pointer(5)}},
        resource::Assume{every_atom(), "a trusted block"},
        resource::Return{{var(0)}, {pointer(5)}},
        resource::Unwind{},
        resource::Terminate{},
        resource::Require{resource::below(var(0), var(2))},
        resource::Store{pointer(4), 1, pointer(5), resource::Version{6}},
        resource::ReadStored{pointer(6), pointer(4), 1, resource::RegionVar{3}, resource::Version{7}},
    };
    for (std::size_t index = 0; index < operations.size(); ++index) {
        const auto next = static_cast<std::uint32_t>(index + 1);
        program.nodes.push_back(resource::Node{
            operations[index], {resource::Edge{EdgeKind::Normal, next}, resource::Edge{EdgeKind::NotNull, 0}}});
    }
    program.nodes.back().edges = {resource::Edge{EdgeKind::Exceptional, 1}, resource::Edge{EdgeKind::True, 2},
                                  resource::Edge{EdgeKind::False, 3}, resource::Edge{EdgeKind::Null, 4}};

    resource::NodeProof taking{resource::NodeState{{resource::equal(var(0), var(1))}, every_atom()},
                               {resource::FromContext{0}, resource::FromEvidence{9}},
                               4,
                               std::nullopt};
    resource::NodeProof instantiating{resource::NodeState{},
                                      {},
                                      std::nullopt,
                                      resource::Instantiation{{resource::RegionVar{0}},
                                                              {resource::Generation{3}},
                                                              {resource::RegionVar{3}},
                                                              {resource::Version{8}, resource::Version{9}},
                                                              {var(2)}}};
    function.nodes = {taking, instantiating, resource::NodeProof{}};
    function.edges.push_back(resource::EdgeProof{
        0,
        1,
        false,
        {resource::SplitRange{0, var(1)}, resource::JoinRange{0, 1, resource::Version{10}},
         resource::SplitPermission{2}, resource::JoinPermission{2, 3}, resource::Forget{1}, resource::DropChunk{0},
         resource::DropRelease{0}, resource::DropGuarded{0}, resource::Revise{1, resource::Version{11}},
         resource::Close{0, 1, 0, resource::Ownership{4, 2, ObjectState::Initialized, ReleaseForm::OperatorDelete, ""}},
         resource::Weaken{0}, resource::Unhold{1}},
        {resource::FromEvidence{0}}});
    function.edges.push_back(resource::EdgeProof{19, 0, true, {}, {resource::FromContext{2}}});
    // A leaf closed over nothing, as the leaf of a null pointer is.
    function.edges.push_back(resource::EdgeProof{
        20,
        1,
        false,
        {resource::Close{1, std::nullopt, std::nullopt,
                         resource::Ownership{1, 1, ObjectState::Initialized, ReleaseForm::DeleteScalar, ""}}},
        {}});
    certificate.functions.push_back(function);
    certificate.functions.push_back(resource::FunctionCertificate{});
    return certificate;
}

bool refused_with(std::string_view text, std::string_view expected) {
    const auto read = artifact::read_certificate(text);
    if (!read.has_value() && read.error().find(expected) != std::string::npos) {
        return true;
    }
    std::cerr << "     read otherwise: " << (read ? std::string("accepted") : read.error()) << '\n';
    return false;
}

std::string replaced(std::string text, std::string_view from, std::string_view to) {
    const std::size_t at = text.find(from);
    if (at == std::string::npos) {
        return "the text holds no '" + std::string(from) + "'";
    }
    return text.replace(at, from.size(), to);
}

// SPEC: MEM-021
CPPL_TEST(EveryFormerIsReadBackToTheSameBytes) {
    const std::string text = artifact::write_certificate(every_former());
    const auto read = artifact::read_certificate(text);
    CPPL_CHECK(read.has_value());
    if (!read) {
        std::cerr << "     refused: " << read.error() << '\n';
        return;
    }
    CPPL_CHECK(artifact::write_certificate(*read) == text);
    CPPL_CHECK(read->binding == every_former().binding);
    CPPL_CHECK(read->imports == every_former().imports);
    CPPL_CHECK(read->functions.size() == 2);
    CPPL_CHECK(read->functions[0].program.nodes.size() == std::variant_size_v<resource::Operation>);
    CPPL_CHECK(read->functions[0].edges[0].steps.size() == std::variant_size_v<resource::GhostStep>);
    CPPL_CHECK(read->functions[0].nodes[1].instantiation == every_former().functions[0].nodes[1].instantiation);
    CPPL_CHECK(read->functions[0].nodes[0].input == every_former().functions[0].nodes[0].input);
    CPPL_CHECK(read->functions[0].nodes[0].chunk == std::optional<std::uint32_t>(4));
    CPPL_CHECK(read->functions[0].edges[1].infeasible);
    // Each operation is read as the one written, in the variant's order.
    for (std::size_t index = 0; index < read->functions[0].program.nodes.size(); ++index) {
        CPPL_CHECK(read->functions[0].program.nodes[index].operation.index() == index);
    }
    // Each ghost step likewise; a close names the chunk and the authority it
    // closes over, or neither, and what the leaf owns then (MEM-071).
    const std::vector<resource::GhostStep>& steps = read->functions[0].edges[0].steps;
    for (std::size_t index = 0; index < steps.size(); ++index) {
        CPPL_CHECK(steps[index].index() == index);
    }
    const resource::Ownership block{4, 2, ObjectState::Initialized, ReleaseForm::OperatorDelete, ""};
    const auto* over_storage = std::get_if<resource::Close>(&steps[9]);
    CPPL_CHECK(over_storage != nullptr && over_storage->stored == 0 &&
               over_storage->chunk == std::optional<std::uint32_t>(1) &&
               over_storage->token == std::optional<std::uint32_t>(0) && over_storage->owns == block);
    CPPL_CHECK(read->functions[0].edges.size() == 3);
    CPPL_CHECK(read->functions[0].edges[2].steps.size() == 1);
    const auto* over_nothing = std::get_if<resource::Close>(&read->functions[0].edges[2].steps.front());
    CPPL_CHECK(over_nothing != nullptr);
    CPPL_CHECK(over_nothing->stored == 1);
    CPPL_CHECK(!over_nothing->chunk);
    CPPL_CHECK(!over_nothing->token);
    // The operations of a stored pointer keep each operand in its place
    // (MEM-070).
    const resource::Store stored{resource::PointerVar{4}, 1, resource::PointerVar{5}, resource::Version{6}};
    const resource::ReadStored fetched{resource::PointerVar{6}, resource::PointerVar{4}, 1, resource::RegionVar{3},
                                       resource::Version{7}};
    const auto* store = std::get_if<resource::Store>(&read->functions[0].program.nodes[21].operation);
    const auto* stored_read = std::get_if<resource::ReadStored>(&read->functions[0].program.nodes[22].operation);
    CPPL_CHECK(store != nullptr);
    CPPL_CHECK(*store == stored);
    CPPL_CHECK(stored_read != nullptr);
    CPPL_CHECK(*stored_read == fetched);
    // One function per line at least, so a certificate can be read by eye.
    CPPL_CHECK(text.starts_with("(cppl-resource-certificate 1\n(binding "));
    CPPL_CHECK(text.find("\n(node (assign 1 ") != std::string::npos);
    CPPL_CHECK(text.find("\n(edge-proof 0 1 feasible (steps (split-range 0 (var 1)) ") != std::string::npos);
}

// SPEC: MEM-021
CPPL_TEST(WhatTheWriterWouldNotWriteIsRefused) {
    const std::string text = artifact::write_certificate(every_former());
    CPPL_CHECK(refused_with("(cppl-evidence 1\n", "not a C++L resource certificate"));
    CPPL_CHECK(refused_with(replaced(text, "certificate 1", "certificate 2"), "format version 2"));
    CPPL_CHECK(refused_with(text + " ", "canonical"));
    CPPL_CHECK(refused_with(text + "()", "bytes follow"));
    CPPL_CHECK(refused_with(replaced(text, "(node (assign 1", "(node  (assign 1"), "canonical"));
    CPPL_CHECK(refused_with(replaced(text, "(assign 1", "(assign 01"), "canonical"));
    CPPL_CHECK(refused_with(replaced(text, "(node (assign", "(node (assert"), "an operation was expected"));
    CPPL_CHECK(refused_with(replaced(text, "(forget 1)", "(remember 1)"), "a ghost step was expected"));
    CPPL_CHECK(refused_with(replaced(text, "indeterminate", "undefined"), "an object state"));
    CPPL_CHECK(refused_with(replaced(text, "thread-local", "fiber-local"), "a storage kind"));
    CPPL_CHECK(refused_with(replaced(text, "delete-array", "delete-twice"), "a release form"));
    CPPL_CHECK(refused_with(replaced(text, "(edge not-null", "(edge maybe-null"), "an edge kind"));
    CPPL_CHECK(refused_with(replaced(text, " imported (logical", " inferred (logical"), "origin"));
    CPPL_CHECK(refused_with(replaced(text, " feasible (steps", " possible (steps"), "'feasible' or 'infeasible'"));
    CPPL_CHECK(refused_with(replaced(text, " yes)", " maybe)"), "'yes' or 'no'"));
    CPPL_CHECK(refused_with(replaced(text, "(from-context 0)", "(from-hope 0)"), "'from-context' or"));
    CPPL_CHECK(refused_with(replaced(text, "(taking 4)", "(took 4)"), "'taking' or 'none'"));
    CPPL_CHECK(refused_with(replaced(text, "(edge-proof 0 1", "(edge-proof 4294967296 1"), "outside the range"));
    CPPL_CHECK(refused_with(
        replaced(text, "(chunk (place 0 1 (lit 0 s 0) (var 1)) 3 2", "(chunk (place 0 1 (lit 0 s 0) (var 1)) 3 256"),
        "outside the range"));
    // The forms of a stored leaf (MEM-070, MEM-071): the mark of an owned
    // authority, how a leaf is held, how a closed one stands to null, what a
    // close names, and a list of no stored leaf, which the writer leaves out.
    CPPL_CHECK(refused_with(replaced(text, " owned)", " owed)"), "'owned' or the end of a token"));
    CPPL_CHECK(refused_with(replaced(text, "(open 6)", "(ajar 6)"), "'open' or 'closed'"));
    CPPL_CHECK(refused_with(replaced(text, "(closed maybe-null", "(closed perhaps-null"), "a nullness"));
    CPPL_CHECK(
        refused_with(replaced(text, "(over-chunk 1)", "(over-chunk 1 2)"), "at most one chunk and one authority"));
    CPPL_CHECK(refused_with(replaced(text, "(null))", "(null) (stored))"), "canonical"));
    // Cut anywhere, it is not a certificate.
    for (std::size_t length = 0; length < text.size(); ++length) {
        if (artifact::read_certificate(std::string_view(text).substr(0, length)).has_value()) {
            CPPL_CHECK(false);
            std::cerr << "     a prefix of " << length << " bytes was accepted\n";
            break;
        }
    }
}

// SPEC: MEM-021
CPPL_TEST(ListsAndNestingStayWithinTheirBounds) {
    resource::Certificate certificate = every_former();
    auto& call = std::get<resource::Call>(certificate.functions[0].program.nodes[15].operation);
    call.pointers.assign(resource::kMaxVariables, resource::PointerVar{0});
    const std::string at_bound = artifact::write_certificate(certificate);
    CPPL_CHECK(artifact::read_certificate(at_bound).has_value());
    call.pointers.push_back(resource::PointerVar{0});
    CPPL_CHECK(refused_with(artifact::write_certificate(certificate), "more numbers than a certificate may"));

    // A condition nested past the evidence format's depth.
    kernel::Proposition deep = kernel::Proposition::falsity();
    for (std::size_t level = 0; level < artifact::kMaxEvidenceDepth; ++level) {
        deep = kernel::Proposition::implication(kernel::Proposition::falsity(), std::move(deep));
    }
    certificate = every_former();
    certificate.functions[0].program.nodes[1].operation = resource::Branch{deep};
    CPPL_CHECK(refused_with(artifact::write_certificate(certificate), "nest deeper"));
}

// ---------------------------------------------------------------------------
// void local(std::size_t n) { int buffer[n]; }, as a modeled program: storage
// of n leaves acquired and released, which owes 0 <= n.

resource::Function local() {
    resource::Function function;
    function.contract.symbol = "c:@F@local#l#";
    function.contract.implementation = "sha256:3";
    function.contract.logical_parameters = {kZ};
    function.logical = {kZ};
    function.pointers = 1;
    function.regions = 1;
    function.versions = 1;
    resource::Acquire acquire;
    acquire.result = resource::PointerVar{0};
    acquire.region = resource::RegionVar{0};
    acquire.storage = StorageKind::Automatic;
    acquire.form = ReleaseForm::ScopeEnd;
    acquire.leaves = var(0);
    function.nodes.push_back(resource::Node{acquire, {resource::Edge{EdgeKind::Normal, 1}}});
    function.nodes.push_back(resource::Node{resource::Release{resource::PointerVar{0}, ReleaseForm::ScopeEnd, ""},
                                            {resource::Edge{EdgeKind::Normal, 2}}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

// Evidence for each proposition owed, relative to a trusted law stating it,
// or assumed outright; and the certificate that cites it.
struct Produced {
    artifact::EvidenceDocument document;
    resource::Certificate certificate;
    std::string refusal;
};

Produced produce(bool assumed) {
    Produced produced;
    produced.document.kernel = std::string(kernel::kKernelVersion);
    produced.document.core = std::string(kernel::kFormalCoreVersion);
    produced.certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), produced.document.kernel,
                          produced.document.core, "abi=itanium;std=c++20", ""};
    resource::FunctionCertificate function{local(), {}, {}};
    produced.certificate.functions.push_back(function);
    const resource::Function& program = produced.certificate.functions[0].program;
    const kernel::Context definitions;

    resource::NodeState input{program.contract.preconditions, program.contract.pre};
    for (std::uint32_t node = 0; node < program.nodes.size(); ++node) {
        resource::NodeProof proof{input, {}, std::nullopt, std::nullopt};
        if (std::holds_alternative<resource::Release>(program.nodes[node].operation)) {
            proof.chunk = 0;
        }
        const auto derived = resource::derive_node(produced.certificate, definitions, 0, node, proof);
        if (!derived) {
            produced.refusal = derived.error();
            return produced;
        }
        for (const kernel::Proposition& owed : derived->owed) {
            const kernel::Proposition stated = resource::closure(program, input.context, owed);
            artifact::EvidenceObligation obligation;
            obligation.id = "resource-" + std::to_string(produced.document.obligations.size());
            obligation.subject = "leaves are counted";
            obligation.goal = stated;
            if (!assumed) {
                obligation.premises.push_back(artifact::EvidencePremise{"leaves are counted", stated});
                obligation.proof = kernel::ProofTerm::implication_introduction(
                    stated, kernel::ProofTerm::hypothesis(kernel::HypothesisIndex{0}));
            }
            proof.discharges.emplace_back(
                resource::FromEvidence{static_cast<std::uint32_t>(produced.document.obligations.size())});
            produced.document.obligations.push_back(std::move(obligation));
        }
        produced.certificate.functions[0].nodes.push_back(proof);
        for (std::uint32_t edge = 0; edge < derived->edges.size(); ++edge) {
            produced.certificate.functions[0].edges.push_back(resource::EdgeProof{node, edge, false, {}, {}});
            input = derived->edges[edge];
        }
    }
    return produced;
}

// The verdict cppl-recheck reaches: evidence and certificate each written,
// read back and the evidence rechecked by the kernel, against the reviewed
// library models of the configuration the certificate names.
resource::Verdict recheck(const Produced& produced, std::string_view bound_to = {}) {
    const std::string text = artifact::write_evidence(produced.document);
    resource::Certificate certificate = produced.certificate;
    certificate.binding.evidence = artifact::evidence_digest(bound_to.empty() ? text : bound_to);
    const auto evidence = artifact::read_evidence(text);
    const auto read = artifact::read_certificate(artifact::write_certificate(certificate));
    if (!evidence || !read) {
        return resource::Verdict{resource::Assurance::Rejected, {}, "not read back"};
    }
    const artifact::Recheck rechecked = artifact::recheck(*evidence);
    return artifact::check_certificate(*read, text, *evidence, rechecked);
}

// A certificate of one function that returns at once, and so owes nothing.
Produced owing_nothing() {
    Produced made = produce(false);
    made.document.obligations.clear();
    resource::FunctionCertificate& returns = made.certificate.functions[0];
    returns.program.contract.logical_parameters.clear();
    returns.program.logical.clear();
    returns.program.nodes = {resource::Node{resource::Return{}, {}}};
    returns.nodes = {resource::NodeProof{}};
    returns.edges.clear();
    return made;
}

// `size()` of a vector of scalars under `standard` and libstdc++ 16: the key a
// producer reads from Clang at the call.
models::SpecializationKey vector_size(models::Standard standard) {
    models::SpecializationKey made;
    made.configuration = models::Configuration{standard, models::LibraryFamily::Libstdcxx, 16};
    made.specialization.family = models::Family::Vector;
    made.specialization.scalar_element = true;
    made.operation = models::Operation::Size;
    made.object_leaves = 3;
    made.symbol = "c:@N@std@S@vector@F@size#";
    return made;
}

bool refused_by(const resource::Verdict& verdict, std::string_view rule) {
    if (verdict.assurance == resource::Assurance::Rejected && verdict.refusal.find(rule) != std::string::npos) {
        return true;
    }
    std::cerr << "     refused otherwise: " << verdict.refusal << '\n';
    return false;
}

// SPEC: MEM-020
// SPEC: MEM-021
CPPL_TEST(ACertificateIsCheckedAgainstTheEvidenceTheKernelRechecked) {
    const Produced produced = produce(false);
    CPPL_CHECK(produced.refusal.empty());
    CPPL_CHECK(produced.document.obligations.size() == 1);
    const resource::Verdict verdict = recheck(produced);
    CPPL_CHECK(verdict.assurance == resource::Assurance::Conditional);
    CPPL_CHECK(verdict.refusal.empty());
    CPPL_CHECK(verdict.assumptions.size() == 1);
    if (!verdict.assumptions.empty()) {
        CPPL_CHECK(verdict.assumptions[0].kind == resource::Assumption::Kind::RelativeEvidence);
        CPPL_CHECK(verdict.assumptions[0].name == "leaves are counted");
    }
}

// SPEC: MEM-020
// SPEC: MEM-021
CPPL_TEST(EvidenceThatIsAnothersRefusedOrAssumedDischargesNothing) {
    const Produced produced = produce(false);
    // Bound to other evidence: one byte more.
    CPPL_CHECK(refused_by(recheck(produced, artifact::write_evidence(produced.document) + " "), "MEM-021"));

    // Evidence another kernel accepted is not rechecked, so names nothing:
    // not even for a certificate that owes nothing to it.
    Produced other_kernel = produced;
    other_kernel.document.kernel = "another kernel";
    CPPL_CHECK(recheck(other_kernel).assurance == resource::Assurance::Rejected);
    Produced owes_nothing = owing_nothing();
    owes_nothing.document.kernel = other_kernel.document.kernel;
    CPPL_CHECK(refused_by(recheck(owes_nothing), "MEM-021"));
    // Both inventories are empty. Matching lengths cannot restore
    // a kernel context after rejection of the document itself.
    const auto refused = artifact::recheck(owes_nothing.document);
    CPPL_CHECK(refused.refused.has_value());
    const auto text = artifact::write_evidence(owes_nothing.document);
    const auto bound = artifact::certificate_evidence(text, owes_nothing.document, refused);
    CPPL_CHECK(bound.context == nullptr);
    CPPL_CHECK(bound.obligations.empty());
    owes_nothing.document.kernel = produced.document.kernel;
    const auto accepted = artifact::recheck(owes_nothing.document);
    CPPL_CHECK(
        artifact::certificate_evidence(artifact::write_evidence(owes_nothing.document), owes_nothing.document, accepted)
            .context == &accepted.context);
    CPPL_CHECK(recheck(owes_nothing).assurance == resource::Assurance::Checked);

    // An explicit assumption has a well-formed statement and discharges nothing.
    const Produced assumed = produce(true);
    CPPL_CHECK(assumed.refusal.empty());
    const auto assumptions = artifact::recheck(assumed.document);
    CPPL_CHECK(assumptions.passed());
    CPPL_CHECK(!assumptions.obligations.empty());
    CPPL_CHECK(assumptions.obligations.front().status == artifact::RecheckStatus::Trusted);
    CPPL_CHECK(refused_by(recheck(assumed), "MEM-020"));

    // A proof the kernel refuses discharges nothing either.
    Produced forged = produced;
    forged.document.obligations[0].proof = kernel::ProofTerm::reflexivity();
    CPPL_CHECK(refused_by(recheck(forged), "MEM-020"));
}

// SPEC: MEM-019
CPPL_TEST(AnAssertedModelIsTheReviewedCatalogsUnderTheBindingsConfiguration) {
    constexpr auto standards = std::to_array<models::Standard>(
        {models::Standard::Cxx17, models::Standard::Cxx20, models::Standard::Cxx23, models::Standard::Cxx26});
    for (const models::Standard standard : standards) {
        const models::SpecializationKey key = vector_size(standard);
        const auto model = models::summary(key);
        CPPL_CHECK(model.has_value());
        if (!model) {
            continue;
        }
        Produced produced = owing_nothing();
        produced.certificate.binding.configuration =
            models::configuration_component(key.configuration) + ";target=x86_64-linux";
        produced.certificate.imports = {*model};
        CPPL_CHECK(artifact::library_catalog(produced.certificate).size() == 1);
        CPPL_CHECK(recheck(produced).assurance == resource::Assurance::Checked);

        // Under another standard's configuration it is no reviewed model.
        Produced other = produced;
        other.certificate.binding.configuration = models::configuration_component(
            vector_size(standard == models::Standard::Cxx17 ? models::Standard::Cxx20 : models::Standard::Cxx17)
                .configuration);
        CPPL_CHECK(artifact::library_catalog(other.certificate).empty());
        CPPL_CHECK(refused_by(recheck(other), "MEM-019"));

        // Nor is the model stated otherwise than reviewed: the key it names
        // finds the reviewed one, which it is not.
        Produced stronger = produced;
        stronger.certificate.imports[0].normal.facts.push_back(kernel::Proposition::falsity());
        CPPL_CHECK(artifact::library_catalog(stronger.certificate).size() == 1);
        CPPL_CHECK(refused_by(recheck(stronger), "MEM-019"));

        // An import checked elsewhere, and an asserted one naming no model,
        // take nothing from the catalog.
        Produced imported = produced;
        imported.certificate.imports[0].origin = resource::SummaryOrigin::Imported;
        CPPL_CHECK(artifact::library_catalog(imported.certificate).empty());
        Produced unnamed = produced;
        unnamed.certificate.imports[0].implementation = "sha256:4";
        CPPL_CHECK(artifact::library_catalog(unnamed.certificate).empty());
    }
}

} // namespace
