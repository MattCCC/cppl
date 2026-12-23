// The contents of a version (SPEC.md MEM-062): a read of an object yields the
// value its version's contents hold, and a value written is the contents of
// the version the write makes.
//
// Each body is lowered by the bridge, its certificate is produced through the
// checker's own rules, every proposition it cites is put to the kernel as the
// compile's gate puts it, and the independent checker decides. A subscript
// bounded by a branch on the same unchanged object, a value written then used
// as a bound, and a bound that survives a write to another object are
// Checked. Their twins are refused by the checker: the bounded object written
// between the test and the use (directly, through a pointer, through a
// reference, on one route of a meet, around a loop's back edge) and a bound on
// one object used for another. The rules that keep a named version's
// contents one value -- no assignment of its variable while it is held, none
// by a read or a call, one leaf stored, no join, call or contract version
// named -- are put to the checker one by one, the equality is shown to be the
// checker's own derivation, and a program naming contents is written and read
// back. Each lowered case runs in C++17, C++20, C++23 and C++26.
//
// The value an assignment stores in a scalar member of an automatic class
// object is the member's contents too, so a division by a member that a test
// of the same member bounds is Checked. Its twins, written out in
// `tests/fixtures/negative/resource_member_contents/unnamed.cpp`, are
// refused: the member written in between, another object's member, another
// member, an element of an array member, a member only aggregate
// initialization wrote, and a member routes that wrote it meet with.
//
// SPEC: MEM-011, MEM-017, MEM-018, MEM-019, MEM-020, MEM-062, MEM-063, MEM-066
// TRUST.md TCB-MEM-006, 15.1

#include "cppl/artifact/certificate.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <filesystem>
#include <fstream>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_program_test;

namespace {

const std::string kDigest(64, 'a');

using Plan = std::vector<std::vector<obligations::PlannedChunk>>;

Plan plan_of(const clangbridge::ResourceProgram& lowered) {
    Plan plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            if (object.runs.empty()) {
                entry.push_back(obligations::PlannedChunk{object.region, object.state, object.version});
                continue;
            }
            for (const auto& run : object.runs) {
                entry.push_back(obligations::PlannedChunk{object.region, run.state, run.version,
                                                          obligations::PlannedLeaves{run.lo, run.hi}});
            }
        }
    }
    return plan;
}

resource::Binding binding() {
    return resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                             std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", kDigest};
}

// A certificate produced for one lowered function, the evidence of every
// proposition it cites as the kernel found it, and the verdict on the two.
struct Decided {
    std::expected<obligations::ProducedCertificate, std::string> produced = std::unexpected("not produced");
    resource::Certificate certificate;
    resource::Evidence evidence;
    resource::Verdict verdict;
};

const kernel::Context& definitions() {
    static const kernel::Context empty;
    return empty;
}

Decided decide(const clangbridge::ResourceProgram& lowered) {
    Decided decided;
    decided.certificate.binding = binding();
    resource::Function program = lowered.program;
    program.contract.implementation = "sha256:test";
    decided.certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    const Plan plan = plan_of(lowered);
    decided.produced = obligations::produce_certificate(decided.certificate, definitions(), 0, plan, 0);
    if (!decided.produced) {
        return decided;
    }
    decided.evidence.digest = kDigest;
    decided.evidence.context = &definitions();
    for (const auto& goal : decided.produced->obligations) {
        resource::EvidenceEntry entry{goal, resource::EvidenceEntry::Status::Unproven, {}};
        if (const auto candidate = automation::propose(definitions(), goal)) {
            const auto checked = kernel::check(definitions(), goal, candidate->proof, kernel::CoreLimits{});
            if (checked && checked->proposition() == goal) {
                entry.status = resource::EvidenceEntry::Status::Proven;
            }
        }
        decided.evidence.obligations.push_back(std::move(entry));
    }
    decided.verdict = resource::check(decided.certificate, decided.evidence);
    return decided;
}

std::string named(std::string_view name, std::string_view standard) {
    return "'" + std::string(name) + "' in " + std::string(standard);
}

void expect_checked(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    const Decided decided = decide(program_of(lowered, name));
    if (!decided.produced) {
        testing::fail(__FILE__, line, named(name, standard) + " has no certificate: " + decided.produced.error());
        return;
    }
    if (decided.verdict.assurance != resource::Assurance::Checked || !decided.verdict.assumptions.empty()) {
        testing::fail(__FILE__, line, named(name, standard) + " is not checked: " + decided.verdict.refusal);
    }
}

void expect_refused(const Lowered& lowered, std::string_view name, std::string_view rule, std::string_view standard,
                    int line) {
    const Decided decided = decide(program_of(lowered, name));
    const std::string refusal = decided.produced ? decided.verdict.refusal : decided.produced.error();
    if (decided.produced && decided.verdict.assurance != resource::Assurance::Rejected) {
        testing::fail(__FILE__, line, named(name, standard) + " was not refused");
    } else if (refusal.find(rule) == std::string::npos) {
        testing::fail(__FILE__, line, named(name, standard) + " was refused otherwise: " + refusal);
    }
}

template <typename Op> std::vector<std::size_t> nodes_of(const resource::Function& program) {
    std::vector<std::size_t> found;
    for (std::size_t index = 0; index < program.nodes.size(); ++index) {
        if (std::holds_alternative<Op>(program.nodes[index].operation)) {
            found.push_back(index);
        }
    }
    return found;
}

std::optional<resource::LogicalVar> named_by(const resource::Function& program, resource::Version version) {
    for (const auto& contents : program.contents) {
        if (contents.version == version) {
            return contents.value;
        }
    }
    return std::nullopt;
}

const char* const kBodies = "verified int bounded(unsigned i)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (i < 4u)\n"
                            "        return a[i];\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int local_bound(unsigned n)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned i = n;\n"
                            "    if (i < 4u)\n"
                            "        return a[i];\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int written()\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned i;\n"
                            "    i = 3u;\n"
                            "    return a[i];\n"
                            "}\n"
                            "verified int initialized()\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned i = 2u;\n"
                            "    return a[i];\n"
                            "}\n"
                            "verified int another(unsigned i, unsigned j)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (i < 4u) {\n"
                            "        j = 9u;\n"
                            "        a[0] = 1;\n"
                            "        return a[i];\n"
                            "    }\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int through(unsigned i)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned* p = &i;\n"
                            "    if (*p < 4u)\n"
                            "        return a[i];\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int rewritten(unsigned i, unsigned j)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (i < 4u) {\n"
                            "        i = j;\n"
                            "        return a[i];\n"
                            "    }\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int pointer(unsigned i, unsigned j)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned* p = &i;\n"
                            "    if (i < 4u) {\n"
                            "        *p = j;\n"
                            "        return a[i];\n"
                            "    }\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int reference(unsigned i, unsigned j)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned& r = i;\n"
                            "    if (i < 4u) {\n"
                            "        r = j;\n"
                            "        return a[i];\n"
                            "    }\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int one_route(unsigned i, unsigned j, bool c)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (i < 4u) {\n"
                            "        if (c)\n"
                            "            i = j;\n"
                            "        return a[i];\n"
                            "    }\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int looped(unsigned i, unsigned j, unsigned n)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (i < 4u) {\n"
                            "        unsigned k = 0u;\n"
                            "        while (k < n) {\n"
                            "            i = j;\n"
                            "            k = k + 1u;\n"
                            "        }\n"
                            "        return a[i];\n"
                            "    }\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int other_object(unsigned i, unsigned j)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    if (i < 4u)\n"
                            "        return a[j];\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int beyond()\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned i;\n"
                            "    i = 4u;\n"
                            "    return a[i];\n"
                            "}\n"
                            "verified int compound(unsigned i)\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned k = 0u;\n"
                            "    k += 1u;\n"
                            "    if (i < 4u)\n"
                            "        return a[i];\n"
                            "    return 0;\n"
                            "}\n"
                            "verified int compound_named()\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned k = 1u;\n"
                            "    k += 1u;\n"
                            "    ++k;\n"
                            "    return a[k];\n"
                            "}\n"
                            "verified int compound_bound()\n"
                            "{\n"
                            "    int a[4] = {};\n"
                            "    unsigned k = 2u;\n"
                            "    k += 1u;\n"
                            "    ++k;\n"
                            "    return a[k];\n"
                            "}\n";

// ---------------------------------------------------------------------------
// Rule-level cases, built by hand: one automatic scalar whose contents at
// version 1 are named by variable 0.

const kernel::IntType kInt32{32, kernel::Signedness::Signed};
const kernel::Type kInt{kInt32};

resource::Function scalar_function() {
    resource::Function function;
    function.contract.symbol = "c:@F@scalar#";
    function.contract.implementation = "sha256:scalar";
    function.logical = {kInt, kInt, kInt, kInt, kInt};
    function.pointers = 2;
    function.regions = 1;
    function.versions = 4;
    function.contents = {resource::Contents{resource::Version{1}, resource::LogicalVar{0}}};
    function.nodes = {resource::Node{resource::Return{}, {}}};
    return function;
}

resource::Chunk held(resource::Version version, resource::ObjectState state = resource::ObjectState::Initialized,
                     std::int64_t hi = 1) {
    return resource::Chunk{resource::Footprint{resource::RegionVar{0}, resource::Generation{0}, resource::integer(0),
                                               resource::integer(hi)},
                           resource::Fraction::whole(), state, version};
}

resource::NodeState holding(const resource::Chunk& chunk) {
    resource::NodeState state;
    state.resources.chunks = {chunk};
    state.resources.provenance = {resource::Provenance{resource::PointerVar{1}, resource::RegionVar{0},
                                                       resource::Generation{0}, resource::integer(0),
                                                       resource::integer(0), chunk.footprint.hi, 1}};
    return state;
}

std::expected<resource::NodeDerivation, std::string> derive(const resource::Function& function, resource::Node node,
                                                            const resource::NodeState& input,
                                                            std::optional<std::uint32_t> chunk) {
    resource::Certificate document;
    document.binding = binding();
    resource::Function program = function;
    program.nodes = {std::move(node)};
    document.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    return resource::derive_node(document, definitions(), 0, 0, resource::NodeProof{input, {}, chunk, std::nullopt});
}

resource::Node normal(resource::Operation operation) {
    return resource::Node{std::move(operation), {resource::Edge{resource::EdgeKind::Normal, 0}}};
}

bool refused_by(const std::expected<resource::NodeDerivation, std::string>& derived, std::string_view rule) {
    return !derived && derived.error().find(rule) != std::string::npos;
}

kernel::Term variable(std::uint32_t index) {
    return kernel::Term::variable(kernel::VarIndex{index});
}

} // namespace

// The lowering names the contents of what `=` and an initializer store and
// of a parameter's object, assigning the variable just before the store. It
// names what a compound assignment stores (MEM-063) by the operation over the
// operands' contents, and nothing an array element stores.
CPPL_TEST(the_lowering_names_stored_contents) {
    const char* const source = "verified int stores(int p)\n"
                               "{\n"
                               "    int x = 5;\n"
                               "    x = 7;\n"
                               "    x += p;\n"
                               "    int a[2] = {};\n"
                               "    a[0] = x;\n"
                               "    return x;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        const auto& stores = program_of(*lowered, "stores");
        check_well_formed(stores);
        const resource::Function& program = stores.program;
        // The parameter's, the initializer's, the assignment's and the
        // compound assignment's.
        CPPL_CHECK_EQ(program.contents.size(), std::size_t{4});
        std::size_t assigned = 0;
        std::size_t literal = 0;
        for (const std::size_t index : nodes_of<resource::Write>(program)) {
            const auto& write = std::get<resource::Write>(program.nodes[index].operation);
            const auto variable = named_by(program, write.version);
            if (!variable) {
                continue;
            }
            ++assigned;
            const auto* assign = std::get_if<resource::Assign>(&program.nodes[index - 1].operation);
            CPPL_CHECK(assign != nullptr);
            CPPL_CHECK(assign->target == *variable);
            if (assign != nullptr && std::holds_alternative<kernel::Literal>(assign->value.node)) {
                ++literal;
            }
        }
        // `x = 7` by its literal and `x += p` by the sum; `a[0] = x` names
        // nothing.
        CPPL_CHECK_EQ(assigned, std::size_t{2});
        CPPL_CHECK_EQ(literal, std::size_t{1});
        std::size_t begun = 0;
        for (const std::size_t index : nodes_of<resource::Begin>(program)) {
            const auto& begin = std::get<resource::Begin>(program.nodes[index].operation);
            if (named_by(program, begin.version)) {
                ++begun;
            }
        }
        CPPL_CHECK_EQ(begun, std::size_t{2});
    }
}

// SPEC: MEM-020, MEM-057, MEM-062
CPPL_TEST(a_bound_on_an_unchanged_object_is_its_contents) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kBodies, standard);
        for (const std::string_view name :
             {"bounded", "local_bound", "written", "initialized", "another", "through", "compound", "compound_named"}) {
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// SPEC: MEM-020, MEM-062
CPPL_TEST(a_bound_on_changed_or_other_contents_is_refused) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kBodies, standard);
        for (const std::string_view name :
             {"rewritten", "pointer", "reference", "one_route", "looped", "other_object", "beyond", "compound_bound"}) {
            expect_refused(*lowered, name, "MEM-020", standard, __LINE__);
        }
    }
}

// The checker derives the equality; the certificate only cites it. Without
// the program naming the contents, or with another variable naming them,
// the certificate the producer made is rejected (MEM-062).
CPPL_TEST(the_equality_is_the_checkers_own) {
    const auto lowered = lower(kBodies, "c++20");
    const Decided decided = decide(program_of(*lowered, "bounded"));
    CPPL_CHECK(decided.produced.has_value());
    CPPL_CHECK(decided.verdict.assurance == resource::Assurance::Checked);
    const resource::Function& program = decided.certificate.functions[0].program;
    CPPL_CHECK(!program.contents.empty());

    resource::Certificate unnamed = decided.certificate;
    unnamed.functions[0].program.contents.clear();
    CPPL_CHECK(resource::check(unnamed, decided.evidence).assurance == resource::Assurance::Rejected);

    for (std::uint32_t other = 0; other < program.logical.size(); ++other) {
        resource::Certificate renamed = decided.certificate;
        auto& contents = renamed.functions[0].program.contents;
        if (contents.front().value.value == other ||
            !(program.logical[other] == program.logical[contents.front().value.value])) {
            continue;
        }
        contents.front().value = resource::LogicalVar{other};
        CPPL_CHECK(resource::check(renamed, decided.evidence).assurance == resource::Assurance::Rejected);
    }

    // A read at the named version leaves the equality on its edge.
    const resource::Function function = scalar_function();
    const auto read = derive(function,
                             normal(resource::Read{resource::LogicalVar{1}, resource::LogicalVar{2},
                                                   resource::PointerVar{1}, 1, resource::Version{1}}),
                             holding(held(resource::Version{1})), 0);
    CPPL_CHECK(read.has_value());
    const auto equal = kernel::Proposition::equality(kInt, variable(1), variable(0));
    CPPL_CHECK(read);
    CPPL_CHECK(read->edges.size() == 1);
    CPPL_CHECK(read->edges[0].context.size() == 1);
    CPPL_CHECK(read->edges[0].context[0] == equal);
    // At a version no variable names, the value read is unknown.
    const auto unknown = derive(function,
                                normal(resource::Read{resource::LogicalVar{1}, resource::LogicalVar{2},
                                                      resource::PointerVar{1}, 1, resource::Version{2}}),
                                holding(held(resource::Version{2})), 0);
    CPPL_CHECK(unknown);
    CPPL_CHECK(unknown->edges.size() == 1);
    CPPL_CHECK(unknown->edges[0].context.empty());
}

// Each rule that keeps a named version's contents one value (MEM-062).
CPPL_TEST(named_contents_stay_one_value) {
    const resource::Function function = scalar_function();
    // Its variable is not assigned while a chunk holds the version, but may
    // be once none does.
    const resource::Assign assign{resource::LogicalVar{0}, kernel::Term::literal(kInt32, 1), resource::LogicalVar{4}};
    CPPL_CHECK(
        refused_by(derive(function, normal(assign), holding(held(resource::Version{1})), std::nullopt), "MEM-062"));
    CPPL_CHECK(derive(function, normal(assign), holding(held(resource::Version{2})), std::nullopt).has_value());
    // No read lands in it, and none saves into it.
    CPPL_CHECK(refused_by(derive(function,
                                 normal(resource::Read{resource::LogicalVar{0}, resource::LogicalVar{2},
                                                       resource::PointerVar{1}, 1, resource::Version{2}}),
                                 holding(held(resource::Version{2})), 0),
                          "MEM-062"));
    CPPL_CHECK(refused_by(derive(function,
                                 normal(resource::Read{resource::LogicalVar{1}, resource::LogicalVar{0},
                                                       resource::PointerVar{1}, 1, resource::Version{2}}),
                                 holding(held(resource::Version{2})), 0),
                          "MEM-062"));
    // A named store is of one leaf, the whole chunk: a wider chunk owes it.
    const auto wide = derive(function, normal(resource::Write{resource::PointerVar{1}, 1, resource::Version{1}}),
                             holding(held(resource::Version{2}, resource::ObjectState::Initialized, 2)), 0);
    CPPL_CHECK(wide.has_value());
    CPPL_CHECK(wide && std::ranges::find(wide->owed, resource::equal(resource::integer(2), resource::integer(1))) !=
                           wide->owed.end());
    CPPL_CHECK(refused_by(derive(function, normal(resource::Write{resource::PointerVar{1}, 2, resource::Version{1}}),
                                 holding(held(resource::Version{2}, resource::ObjectState::Initialized, 2)), 0),
                          "MEM-062"));
    // No join version is named: its contents are unknown.
    resource::NodeState two = holding(held(resource::Version{2}));
    CPPL_CHECK(!resource::derive_edge(function, two,
                                      std::vector<resource::GhostStep>{resource::Revise{0, resource::Version{1}}}));
    CPPL_CHECK(resource::derive_edge(function, two,
                                     std::vector<resource::GhostStep>{resource::Revise{0, resource::Version{3}}}));
    // No contract states contents a variable names.
    resource::Function stated = function;
    stated.contract.pre.chunks = {held(resource::Version{1})};
    stated.contract.regions = 1;
    CPPL_CHECK(
        refused_by(derive(stated, normal(resource::Null{resource::PointerVar{1}}), resource::NodeState{}, std::nullopt),
                   "MEM-062"));
    // A variable names one version, and no parameter names any.
    resource::Function twice = function;
    twice.contents.push_back(resource::Contents{resource::Version{2}, resource::LogicalVar{0}});
    CPPL_CHECK(
        refused_by(derive(twice, normal(resource::Null{resource::PointerVar{1}}), resource::NodeState{}, std::nullopt),
                   "MEM-062"));
    resource::Function parameter = function;
    parameter.contract.logical_parameters = {kInt};
    CPPL_CHECK(refused_by(
        derive(parameter, normal(resource::Null{resource::PointerVar{1}}), resource::NodeState{}, std::nullopt),
        "MEM-062"));
}

// A call may change what it is given, so it never instantiates a version
// whose contents a variable names (MEM-019, MEM-062).
CPPL_TEST(a_call_never_instantiates_named_contents) {
    resource::Summary callee;
    callee.symbol = "c:@F@set#*I#";
    callee.implementation = "sha256:set";
    callee.origin = resource::SummaryOrigin::Checked;
    callee.pointer_parameters = 1;
    callee.regions = 1;
    const resource::Chunk chunk{resource::Footprint{resource::RegionVar{0}, resource::Generation{0},
                                                    resource::integer(0), resource::integer(1)},
                                resource::Fraction::whole(), resource::ObjectState::Initialized, resource::Version{0}};
    const resource::Provenance at{resource::PointerVar{0},
                                  resource::RegionVar{0},
                                  resource::Generation{0},
                                  resource::integer(0),
                                  resource::integer(0),
                                  resource::integer(1),
                                  1};
    callee.pre.chunks = {chunk};
    callee.pre.provenance = {at};
    callee.normal.state.chunks = {chunk};

    resource::Function caller = scalar_function();
    caller.contract.symbol = "c:@F@caller#";
    caller.callees = {resource::Callee{callee.symbol, callee.implementation}};
    resource::Certificate document;
    document.binding = binding();
    resource::Function program = caller;
    program.nodes = {normal(resource::Call{0, {}, {resource::PointerVar{1}}, {}, {}, {}})};
    document.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    resource::Function body = scalar_function();
    body.contract = callee;
    body.contents.clear();
    body.logical.clear();
    body.pointers = 1;
    body.nodes = {resource::Node{resource::Return{}, {}}};
    document.functions.push_back(resource::FunctionCertificate{std::move(body), {}, {}});
    for (const std::uint32_t version : {1U, 2U}) {
        resource::Instantiation with;
        with.regions = {resource::RegionVar{0}};
        with.generations = {resource::Generation{0}};
        with.versions = {resource::Version{version}};
        const auto derived = resource::derive_node(
            document, definitions(), 0, 0,
            resource::NodeProof{holding(held(resource::Version{version})), {}, std::nullopt, with});
        if (version == 1) {
            CPPL_CHECK(refused_by(derived, "MEM-062"));
        } else {
            CPPL_CHECK(derived.has_value());
        }
    }
}

// The names are part of the program the certificate's text carries, written
// only where there are any, and read back the same (MEM-021).
CPPL_TEST(named_contents_are_written_and_read_back) {
    const auto lowered = lower(kBodies, "c++23");
    const Decided decided = decide(program_of(*lowered, "local_bound"));
    CPPL_CHECK(decided.produced.has_value());
    const std::string text = artifact::write_certificate(decided.certificate);
    CPPL_CHECK(text.find("(contents (named ") != std::string::npos);
    const auto read = artifact::read_certificate(text);
    CPPL_CHECK(read.has_value());
    CPPL_CHECK(read);
    CPPL_CHECK(read->functions.size() == 1);
    CPPL_CHECK(read->functions[0].program == decided.certificate.functions[0].program);
    // An empty list is not the canonical spelling of none.
    resource::Certificate none = decided.certificate;
    none.functions[0].program.contents.clear();
    std::string spelled = artifact::write_certificate(none);
    CPPL_CHECK(spelled.find("(contents") == std::string::npos);
    const auto nodes = spelled.find("\n(nodes");
    CPPL_CHECK(nodes != std::string::npos);
    if (nodes != std::string::npos) {
        spelled.insert(nodes, " (contents)");
        CPPL_CHECK(!artifact::read_certificate(spelled).has_value());
    }
}

// ---------------------------------------------------------------------------
// Scalar members of an automatic class object (MEM-062, MEM-066).

namespace {

const char* const kMembers = "struct Pair {\n"
                             "    unsigned a;\n"
                             "    unsigned b;\n"
                             "};\n"
                             "struct Outer {\n"
                             "    unsigned n;\n"
                             "    Pair inner;\n"
                             "};\n"
                             "verified unsigned assigned(unsigned x, unsigned d)\n"
                             "{\n"
                             "    Pair t;\n"
                             "    t.a = x;\n"
                             "    t.b = d;\n"
                             "    if (t.b != 0u)\n"
                             "        return t.a / t.b;\n"
                             "    return 0u;\n"
                             "}\n"
                             "verified unsigned reassigned(unsigned x, unsigned d)\n"
                             "{\n"
                             "    Pair t{x, 0u};\n"
                             "    t.b = d;\n"
                             "    if (t.b != 0u)\n"
                             "        return t.a / t.b;\n"
                             "    return 0u;\n"
                             "}\n"
                             "verified unsigned stored(unsigned x)\n"
                             "{\n"
                             "    Pair t;\n"
                             "    t.b = 2u;\n"
                             "    return x / t.b;\n"
                             "}\n"
                             "verified unsigned compounded(unsigned x)\n"
                             "{\n"
                             "    Pair t{0u, 0u};\n"
                             "    t.b = 1u;\n"
                             "    t.b += 1u;\n"
                             "    return x / t.b;\n"
                             "}\n"
                             "verified unsigned kept(unsigned x, unsigned d)\n"
                             "{\n"
                             "    Pair t;\n"
                             "    t.b = d;\n"
                             "    if (t.b != 0u) {\n"
                             "        t.a = x;\n"
                             "        return t.a / t.b;\n"
                             "    }\n"
                             "    return 0u;\n"
                             "}\n"
                             "verified unsigned pointed(unsigned x, unsigned d)\n"
                             "{\n"
                             "    Pair t;\n"
                             "    Pair* p = &t;\n"
                             "    p->b = d;\n"
                             "    if (t.b != 0u)\n"
                             "        return x / p->b;\n"
                             "    return 0u;\n"
                             "}\n"
                             "verified unsigned nested(unsigned x, unsigned d)\n"
                             "{\n"
                             "    Outer o;\n"
                             "    o.inner.b = d;\n"
                             "    if (o.inner.b != 0u)\n"
                             "        return x / o.inner.b;\n"
                             "    return 0u;\n"
                             "}\n"
                             "verified unsigned across_meet(unsigned x, unsigned d)\n"
                             "{\n"
                             "    Pair t;\n"
                             "    t.a = 0u;\n"
                             "    t.b = d;\n"
                             "    if (x > 3u)\n"
                             "        t.a = 1u;\n"
                             "    if (t.b != 0u)\n"
                             "        return x / t.b;\n"
                             "    return 0u;\n"
                             "}\n"
                             "verified unsigned in_loop(unsigned x, unsigned d)\n"
                             "{\n"
                             "    Pair t;\n"
                             "    t.a = 0u;\n"
                             "    t.b = 0u;\n"
                             "    while (t.a < 2u) {\n"
                             "        t.b = d;\n"
                             "        if (t.b != 0u)\n"
                             "            return x / t.b;\n"
                             "        t.a = t.a + 1u;\n"
                             "    }\n"
                             "    return 0u;\n"
                             "}\n";

// The refused programs, written out beside this file's directory.
std::string written_out(std::string_view name) {
    const std::filesystem::path twins = std::filesystem::path(__FILE__).parent_path().parent_path() / "fixtures" /
                                        "negative" / "resource_member_contents";
    std::ifstream file(twins / (std::string(name) + ".cpp"));
    std::ostringstream text;
    text << file.rdbuf();
    return text.str();
}

} // namespace

// The value an assignment stores in a scalar member of an automatic class
// object is the contents of the member's version: a division by a member a
// test of the same member bounds, by a member holding a value written, after
// a compound assignment, with another member written in between, through a
// local pointer to the object, in a member of class type, by a member no
// route into a meet wrote since, and by a member written in the body of the
// loop that divides by it is defined (MEM-062, MEM-063, MEM-066).
CPPL_TEST(a_members_assigned_value_is_its_contents) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kMembers, standard);
        for (const std::string_view name : {"assigned", "reassigned", "stored", "compounded", "kept", "pointed",
                                            "nested", "across_meet", "in_loop"}) {
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// The assignment is named and stores one leaf: the member is a run of its own
// at the write, whatever its run held, and an element of an array member and
// a member no assignment wrote are named by nothing.
CPPL_TEST(the_lowering_names_what_an_assignment_stores_in_a_member) {
    const auto lowered = lower(kMembers, "c++20");
    for (const auto& [name, writes] : {std::pair<std::string_view, std::size_t>{"assigned", 2}, {"reassigned", 1}}) {
        const resource::Function& program = program_of(*lowered, name).program;
        std::size_t assigned = 0;
        for (const std::size_t index : nodes_of<resource::Write>(program)) {
            const auto& write = std::get<resource::Write>(program.nodes[index].operation);
            const auto variable = named_by(program, write.version);
            CPPL_CHECK(variable.has_value());
            CPPL_CHECK_EQ(write.leaves, std::uint32_t{1});
            const auto* assign = std::get_if<resource::Assign>(&program.nodes[index - 1].operation);
            CPPL_CHECK(assign != nullptr);
            if (variable && assign != nullptr) {
                CPPL_CHECK(assign->target == *variable);
                ++assigned;
            }
        }
        CPPL_CHECK_EQ(assigned, writes);
    }
}

// Their twins are refused: the member written between the test and the use,
// another object's member and another member divided by, an element of an
// array member, a member only aggregate initialization or a copy wrote, a
// member routes that wrote it meet with, and a member a loop's head joins
// (MEM-020, MEM-062, MEM-063).
CPPL_TEST(a_members_other_or_unknown_contents_are_refused) {
    const std::string source = written_out("unnamed");
    CPPL_CHECK(!source.empty());
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name :
             {"rewritten_member", "other_object_member", "other_member", "element_of_member", "initialized_only",
              "copied", "one_route_member", "joined_member", "around_loop"}) {
            expect_refused(*lowered, name, "MEM-020", standard, __LINE__);
        }
    }
}
