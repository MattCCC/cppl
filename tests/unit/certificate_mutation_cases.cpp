// The certificates unit_certificate_mutation_test starts from: each is
// accepted by the resource checker before any mutant of it is made.

#include "certificate_mutation_test_support.hpp"
#include "cppl/artifact/certificate.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/resource_certificate.hpp"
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
#include "resource_program_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

namespace certificate_mutation {
namespace {

namespace kernel = cppl::kernel;
namespace resource = cppl::resource;
namespace models = cppl::resource::models;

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

resource::Binding binding(std::string configuration) {
    return resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                             std::string(kernel::kFormalCoreVersion), std::move(configuration), digest()};
}

Case named(std::string name) {
    Case made;
    made.name = std::move(name);
    made.certificate.binding = binding("c++23 x86_64");
    return made;
}

bool takes_chunk(const resource::Operation& operation) {
    return std::holds_alternative<resource::Begin>(operation) || std::holds_alternative<resource::Read>(operation) ||
           std::holds_alternative<resource::ReadPointer>(operation) ||
           std::holds_alternative<resource::Write>(operation) || std::holds_alternative<resource::End>(operation) ||
           std::holds_alternative<resource::Release>(operation) ||
           std::holds_alternative<resource::Launder>(operation) ||
           std::holds_alternative<resource::Offset>(operation) || std::holds_alternative<resource::Member>(operation);
}

// The producer of resource_check_test.cpp: each node's input is what the
// first edge into it leaves, or what `inputs` states; each proposition owed
// is met by the context where it is a member, and otherwise by a new evidence
// obligation stating its closure, proven.
struct Producer {
    explicit Producer(Case& target) : made(target) {}

    Case& made;
    std::map<std::pair<std::uint32_t, std::uint32_t>, std::vector<resource::GhostStep>> steps;
    std::map<std::uint32_t, resource::Instantiation> instantiations;
    std::map<std::uint32_t, resource::NodeState> inputs;
    std::string refusal;

    std::vector<resource::Discharge> discharge(const resource::Function& function,
                                               const std::vector<kernel::Proposition>& context,
                                               const std::vector<kernel::Proposition>& owed) {
        std::vector<resource::Discharge> discharges;
        for (const auto& proposition : owed) {
            std::optional<std::uint32_t> member;
            for (std::uint32_t index = 0; index < context.size() && !member; ++index) {
                if (context[index] == proposition) {
                    member = index;
                }
            }
            if (member) {
                discharges.emplace_back(resource::FromContext{*member});
                continue;
            }
            discharges.emplace_back(resource::FromEvidence{static_cast<std::uint32_t>(made.obligations.size())});
            made.obligations.push_back(resource::EvidenceEntry{
                resource::closure(function, context, proposition), resource::EvidenceEntry::Status::Proven, {}});
        }
        return discharges;
    }

    std::optional<resource::NodeDerivation> derive(std::size_t function, std::uint32_t node,
                                                   resource::NodeProof& proof) {
        const auto& operation = made.certificate.functions[function].program.nodes[node].operation;
        const std::size_t tries = takes_chunk(operation) ? proof.input.resources.chunks.size() : 1;
        for (std::uint32_t chunk = 0; chunk < tries; ++chunk) {
            if (takes_chunk(operation)) {
                proof.chunk = chunk;
            }
            auto derived = resource::derive_node(made.certificate, *made.definitions, function, node, proof);
            if (derived) {
                return *derived;
            }
            refusal = derived.error();
        }
        return std::nullopt;
    }

    bool produce(const resource::Function& function) {
        made.certificate.functions.push_back(resource::FunctionCertificate{function, {}, {}});
        const std::size_t position = made.certificate.functions.size() - 1;
        std::vector<std::optional<resource::NodeState>> known(function.nodes.size());
        known[0] = resource::NodeState{function.contract.preconditions, function.contract.pre};
        for (const auto& [node, state] : inputs) {
            known[node] = state;
        }
        std::vector<resource::NodeProof> nodes(function.nodes.size());
        std::vector<std::vector<resource::EdgeProof>> per_node(function.nodes.size());
        std::vector<bool> done(function.nodes.size(), false);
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
        auto& result = made.certificate.functions[position];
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

    bool produce_node(const resource::Function& function, std::size_t position, std::uint32_t node,
                      std::vector<std::optional<resource::NodeState>>& known, resource::NodeProof& slot,
                      std::vector<resource::EdgeProof>& edges) {
        const std::optional<resource::NodeState>& given = known[node];
        CPPL_CHECK(given.has_value());
        resource::NodeProof proof{*given, {}, std::nullopt, std::nullopt};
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
            const std::uint32_t target = function.nodes[node].edges[index].target;
            // An edge whose context holds `false` is proven infeasible, and
            // a node only such edges reach starts from what it leaves.
            if (std::find(left.context.begin(), left.context.end(), kernel::Proposition::falsity()) !=
                left.context.end()) {
                edge_proof.infeasible = true;
                edge_proof.discharges = discharge(function, left.context, {kernel::Proposition::falsity()});
                edges.push_back(std::move(edge_proof));
                if (!known[target]) {
                    known[target] = left;
                }
                continue;
            }
            auto stepped = resource::derive_edge(function, left, edge_proof.steps);
            if (!stepped) {
                refusal = stepped.error();
                return false;
            }
            std::optional<resource::NodeState>& reached = known[target];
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
            edges.push_back(std::move(edge_proof));
        }
        return true;
    }
};

void accepted(Case& made, Producer& producer, const resource::Function& function) {
    if (!producer.produce(function)) {
        cppl::testing::fail(__FILE__, __LINE__, made.name + " has no certificate: " + producer.refusal);
    }
}

// void destroy_local() { int* p = new int(42); delete p; }  (RFC 0031 6.8)
resource::Function destroy_local() {
    resource::Function function;
    function.contract.symbol = "c:@F@destroy_local#";
    function.contract.implementation = "sha256:1";
    function.contract.exceptional = resource::Outcome{};
    function.pointers = 2;
    function.regions = 1;
    function.versions = 3;
    resource::Acquire acquire;
    acquire.result = resource::PointerVar{0};
    acquire.region = resource::RegionVar{0};
    acquire.storage = resource::StorageKind::Dynamic;
    acquire.form = resource::ReleaseForm::DeleteScalar;
    acquire.leaves = resource::integer(1);
    function.nodes.push_back(resource::Node{acquire, {normal(1), edge(EdgeKind::Exceptional, 5)}});
    function.nodes.push_back(resource::Node{resource::Begin{resource::PointerVar{1}, resource::PointerVar{0}, 1, 1,
                                                            ObjectState::Initialized, resource::Version{1}},
                                            {normal(2)}});
    function.nodes.push_back(
        resource::Node{resource::End{resource::PointerVar{1}, 1, resource::Version{2}}, {normal(3)}});
    function.nodes.push_back(resource::Node{
        resource::Release{resource::PointerVar{0}, resource::ReleaseForm::DeleteScalar, {}}, {normal(4)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    function.nodes.push_back(resource::Node{resource::Unwind{}, {}});
    return function;
}

// int first(const int* p, int n) requires 0 < n && readable(p, n) { return *p; }
resource::Function first() {
    resource::Function function;
    function.contract.symbol = "c:@F@first#*1I#I#";
    function.contract.implementation = "sha256:2";
    function.contract.logical_parameters = {kZ};
    function.contract.pointer_parameters = 1;
    function.contract.regions = 1;
    function.contract.preconditions = {resource::below(resource::integer(0), var(0))};
    const resource::Chunk shared{
        resource::Footprint{resource::RegionVar{0}, resource::Generation{0}, resource::integer(0), var(0)},
        resource::Fraction{1, 1}, ObjectState::Initialized, resource::Version{0}};
    function.contract.pre.chunks = {shared};
    function.contract.pre.provenance = {resource::Provenance{resource::PointerVar{0}, resource::RegionVar{0},
                                                             resource::Generation{0}, resource::integer(0),
                                                             resource::integer(0), var(0), 1}};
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

// void clear(int* p) requires p == nullptr || writable(p) { if (p != nullptr) *p = 0; }
resource::Function clear() {
    resource::Function function;
    function.contract.symbol = "c:@F@clear#*I#";
    function.contract.implementation = "sha256:3";
    function.contract.pointer_parameters = 1;
    function.contract.regions = 1;
    const resource::Provenance designated{resource::PointerVar{0},
                                          resource::RegionVar{0},
                                          resource::Generation{0},
                                          resource::integer(0),
                                          resource::integer(0),
                                          resource::integer(1),
                                          1};
    const resource::Chunk held{resource::Footprint{resource::RegionVar{0}, resource::Generation{0},
                                                   resource::integer(0), resource::integer(1)},
                               resource::Fraction::whole(), ObjectState::Indeterminate, resource::Version{0}};
    function.contract.pre.guarded = {resource::Guarded{resource::PointerVar{0}, designated, {held}, {}, {}}};
    function.pointers = 1;
    function.regions = 1;
    function.versions = 2;
    function.nodes.push_back(resource::Node{resource::TestNull{resource::PointerVar{0}},
                                            {edge(EdgeKind::NotNull, 1), edge(EdgeKind::Null, 2)}});
    function.nodes.push_back(
        resource::Node{resource::Write{resource::PointerVar{0}, 1, resource::Version{1}}, {normal(2)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    return function;
}

// void touch(int* p) requires writable(p): a library model, asserted.
resource::Summary touch(bool throws) {
    resource::Summary summary;
    summary.symbol = "c:@N@lib@F@touch#*I#";
    summary.implementation = throws ? "cppl-model:touch;2;c++23;libc++" : "cppl-model:touch;1;c++23;libc++";
    summary.origin = resource::SummaryOrigin::Asserted;
    summary.pointer_parameters = 1;
    summary.regions = 1;
    const resource::Chunk held{resource::Footprint{resource::RegionVar{0}, resource::Generation{0},
                                                   resource::integer(0), resource::integer(1)},
                               resource::Fraction::whole(), ObjectState::Indeterminate, resource::Version{0}};
    summary.pre.chunks = {held};
    summary.pre.provenance = {resource::Provenance{resource::PointerVar{0}, resource::RegionVar{0},
                                                   resource::Generation{0}, resource::integer(0), resource::integer(0),
                                                   resource::integer(1), 1}};
    summary.normal.state.chunks = {held};
    summary.normal.state.chunks.front().state = ObjectState::Initialized;
    summary.normal.state.chunks.front().version = resource::Version{1};
    if (throws) {
        summary.exceptional = resource::Outcome{resource::ResourceState{{held}, {}, {}, {}, {}, {}}, {}};
    }
    return summary;
}

// A function calling `callee` once on its pointer parameter; where the callee
// may throw, the call's exceptional edge leaves by an unwind.
resource::Function caller(const resource::Summary& callee, std::string symbol) {
    resource::Function function;
    function.contract.symbol = std::move(symbol);
    function.contract.implementation = "sha256:4";
    function.contract.pointer_parameters = 1;
    function.contract.regions = 1;
    function.contract.pre = callee.pre;
    function.contract.normal = callee.normal;
    function.contract.exceptional = callee.exceptional;
    function.pointers = 1;
    function.regions = 1;
    function.versions = 2;
    function.callees = {resource::Callee{callee.symbol, callee.implementation}};
    resource::Call call;
    call.pointers = {resource::PointerVar{0}};
    // A callee that cannot throw leaves `false` on the exceptional edge,
    // which the certificate proves infeasible.
    function.nodes.push_back(resource::Node{call, {normal(1), edge(EdgeKind::Exceptional, 2)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    function.nodes.push_back(resource::Node{resource::Unwind{}, {}});
    return function;
}

resource::Instantiation same_region() {
    resource::Instantiation instantiation;
    instantiation.regions = {resource::RegionVar{0}};
    instantiation.generations = {resource::Generation{0}};
    instantiation.versions = {resource::Version{0}, resource::Version{1}};
    return instantiation;
}

Case calls(bool throws) {
    const resource::Summary model = touch(throws);
    Case made = named(throws ? "a call of an asserted model that may throw" : "a call of an asserted model");
    made.certificate.imports = {model};
    made.catalog = {model};
    Producer producer{made};
    producer.instantiations[0] = same_region();
    accepted(made, producer, caller(model, "c:@F@caller#*I#"));
    return made;
}

// The model's own body, checked in the same document, and its caller.
Case checked_callee() {
    Case made = named("a call of a function checked in the same document");
    resource::Summary contract = touch(false);
    contract.symbol = "c:@F@touch#*I#";
    contract.implementation = "sha256:5";
    contract.origin = resource::SummaryOrigin::Checked;
    resource::Function body;
    body.contract = contract;
    body.pointers = 1;
    body.regions = 1;
    body.versions = 2;
    body.nodes.push_back(
        resource::Node{resource::Write{resource::PointerVar{0}, 1, resource::Version{1}}, {normal(1)}});
    body.nodes.push_back(resource::Node{resource::Return{}, {}});
    Producer callee{made};
    accepted(made, callee, body);
    Producer producer{made};
    producer.instantiations[0] = same_region();
    accepted(made, producer, caller(contract, "c:@F@caller#*I#"));
    return made;
}

// Two objects' worth of automatic storage: the first leaf's object begun and
// ended, the second never begun, so the region holds leaves at two
// generations; both chunks and the authority are then given up.
Case two_generations() {
    Case made = named("objects at two generations of one region");
    resource::Function function;
    function.contract.symbol = "c:@F@two#";
    function.contract.implementation = "sha256:6";
    function.pointers = 2;
    function.regions = 1;
    function.versions = 4;
    resource::Acquire acquire;
    acquire.result = resource::PointerVar{0};
    acquire.region = resource::RegionVar{0};
    acquire.leaves = resource::integer(2);
    function.nodes.push_back(resource::Node{acquire, {normal(1)}});
    function.nodes.push_back(resource::Node{resource::Begin{resource::PointerVar{1}, resource::PointerVar{0}, 1, 1,
                                                            ObjectState::Initialized, resource::Version{1}},
                                            {normal(2)}});
    function.nodes.push_back(
        resource::Node{resource::End{resource::PointerVar{1}, 1, resource::Version{2}}, {normal(3)}});
    function.nodes.push_back(resource::Node{resource::Return{}, {}});
    Producer producer{made};
    producer.steps[{0, 0}] = {resource::SplitRange{0, resource::integer(1)}};
    producer.steps[{2, 0}] = {resource::DropChunk{0}, resource::DropChunk{0}, resource::DropRelease{0}};
    accepted(made, producer, function);
    return made;
}

} // namespace

const std::string& digest() {
    static const std::string value(64, 'a');
    return value;
}

std::vector<Case> hand_built() {
    std::vector<Case> cases;
    {
        Case made = named("RFC 0031 6.8's allocation and deletion");
        Producer producer{made};
        accepted(made, producer, destroy_local());
        cases.push_back(std::move(made));
    }
    {
        Case made = named("a bound the evidence proves");
        Producer producer{made};
        accepted(made, producer, first());
        cases.push_back(std::move(made));
    }
    {
        Case made = named("a guarded write under its null test");
        Producer producer{made};
        producer.steps[{1, 0}] = {resource::DropChunk{0}};
        producer.inputs[2] = resource::NodeState{};
        accepted(made, producer, clear());
        cases.push_back(std::move(made));
    }
    cases.push_back(calls(false));
    cases.push_back(calls(true));
    cases.push_back(checked_callee());
    cases.push_back(two_generations());
    return cases;
}

// A function that returns at once, beside an asserted model of the reviewed
// catalog: `size()` of a vector of scalars under libstdc++ 16, which only the
// configuration the binding names selects (certificate_text_test.cpp).
Case model_import() {
    Case made = named("an asserted model of the configuration the binding names");
    models::SpecializationKey key;
    key.configuration = models::Configuration{models::Standard::Cxx20, models::LibraryFamily::Libstdcxx, 16};
    key.specialization.family = models::Family::Vector;
    key.specialization.scalar_element = true;
    key.operation = models::Operation::Size;
    key.object_leaves = 3;
    key.symbol = "c:@N@std@S@vector@F@size#";
    const auto model = models::summary(key);
    if (!model) {
        cppl::testing::fail(__FILE__, __LINE__, "the reviewed catalog has no model of vector::size");
    }
    made.certificate.binding = binding(models::configuration_component(key.configuration) + ";target=x86_64-linux");
    made.certificate.imports = {*model};
    made.catalog_from_binding = true;
    resource::Function returns;
    returns.contract.symbol = "c:@F@nothing#";
    returns.contract.implementation = "sha256:7";
    returns.nodes = {resource::Node{resource::Return{}, {}}};
    made.certificate.functions.push_back(resource::FunctionCertificate{returns, {resource::NodeProof{}}, {}});
    return made;
}

std::vector<Case> lowered(std::string_view standard) {
    const char* const source = "verified int pick(int a, int b)\n"
                               "{\n"
                               "    int r = 0;\n"
                               "    if (a > 0 && (b > 0 || !(a < b))) {\n"
                               "        int t = a;\n"
                               "        r = t;\n"
                               "    } else\n"
                               "        r = b;\n"
                               "    return r;\n"
                               "}\n"
                               "verified int count(int n)\n"
                               "{\n"
                               "    int total = 0;\n"
                               "    int i = 0;\n"
                               "    while (i < n) {\n"
                               "        int step = i;\n"
                               "        i = i + 1;\n"
                               "        if (step > 50)\n"
                               "            continue;\n"
                               "        total = total + step;\n"
                               "    }\n"
                               "    return total;\n"
                               "}\n"
                               "verified int via(int a)\n"
                               "{\n"
                               "    int x = a;\n"
                               "    int* p = &x;\n"
                               "    int& r = x;\n"
                               "    *p = 1;\n"
                               "    r = r + a;\n"
                               "    int y;\n"
                               "    p = &y;\n"
                               "    *p = x;\n"
                               "    return *p;\n"
                               "}\n"
                               "verified unsigned walk(unsigned a)\n"
                               "{\n"
                               "    unsigned xs[2] = {a, 1u};\n"
                               "    unsigned* p = xs + 1;\n"
                               "    return *p;\n"
                               "}\n"
                               "verified unsigned quiet(unsigned a) noexcept\n"
                               "{\n"
                               "    unsigned* p = new unsigned(a);\n"
                               "    delete p;\n"
                               "    return a;\n"
                               "}\n";
    const auto unit = resource_program_test::lower(source, standard);
    std::vector<Case> cases;
    for (const std::string_view name : {"pick", "count", "via", "walk", "quiet"}) {
        const auto& lowered_program = resource_program_test::program_of(*unit, name);
        Case made = named("'" + std::string(name) + "' lowered in " + std::string(standard));
        made.certificate.binding = binding("c++ x86_64 memory-safe");
        resource::Function program = lowered_program.program;
        program.contract.implementation = "sha256:test";
        made.certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
        std::vector<std::vector<cppl::obligations::PlannedChunk>> plan;
        for (const auto& live : lowered_program.live) {
            auto& entry = plan.emplace_back();
            for (const auto& object : live) {
                if (object.runs.empty()) {
                    entry.push_back(cppl::obligations::PlannedChunk{object.region, object.state, object.version});
                }
                // An array's elements are held by one chunk per run (MEM-057).
                for (const auto& run : object.runs) {
                    entry.push_back(cppl::obligations::PlannedChunk{object.region, run.state, run.version,
                                                                    cppl::obligations::PlannedLeaves{run.lo, run.hi}});
                }
            }
        }
        const auto produced = cppl::obligations::produce_certificate(made.certificate, *made.definitions, 0, plan, 0);
        if (!produced) {
            cppl::testing::fail(__FILE__, __LINE__, made.name + " has no certificate: " + produced.error());
        }
        for (const auto& goal : produced->obligations) {
            made.obligations.push_back(resource::EvidenceEntry{goal, resource::EvidenceEntry::Status::Proven, {}});
        }
        cases.push_back(std::move(made));
    }
    return cases;
}

resource::Verdict check(const Case& base, const resource::Certificate& certificate,
                        const std::vector<resource::EvidenceEntry>& obligations) {
    resource::Evidence evidence;
    evidence.digest = digest();
    evidence.context = base.definitions.get();
    evidence.obligations = obligations;
    if (base.catalog_from_binding) {
        return resource::check(certificate, evidence, cppl::artifact::library_catalog(certificate));
    }
    return resource::check(certificate, evidence, base.catalog);
}

void put(const Case& base, Tally& tally, const std::string& what, const resource::Certificate& certificate,
         const std::vector<resource::EvidenceEntry>& obligations) {
    ++tally.mutants;
    const resource::Verdict verdict = check(base, certificate, obligations);
    if (verdict.assurance != resource::Assurance::Rejected || verdict.refusal.empty()) {
        tally.accepted.push_back(base.name + ": " + what);
    }
}

void put(const Case& base, Tally& tally, const std::string& what, const resource::Certificate& certificate) {
    put(base, tally, what, certificate, base.obligations);
}

} // namespace certificate_mutation
