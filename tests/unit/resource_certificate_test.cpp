// The certificates of lowered bodies, put to the resource checker (SPEC.md
// MEM-016 to MEM-022, MEM-047 to MEM-052; RFC 0031 MSP-035, MSP-048).
//
// Each body is lowered by the bridge under the profile, its certificate is
// produced through the checker's own rules from the lowering's plan, and the
// independent checker decides it: every program the lowering admits that is
// memory-defined is Checked, with no evidence obligation. The nearest
// negatives are refused by the checker's rules, by name: a read of an object
// with no value, an object initialized on one route only, and programs built
// from a good one with one operation changed -- a local released as if it
// were deleted, released twice, read after its lifetime ended, or left
// unreleased -- the first three also put to `check` with a certificate made
// for them anyway. A refusal says only that memory safety is not
// established. Each case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-011, MEM-012, MEM-013, MEM-018, MEM-019, MEM-047, MEM-048, MEM-050
// TRUST.md TCB-MEM-006

#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_program_test;

namespace {

const std::string kDigest(64, 'a');

// One function's certificate, the evidence it binds and the definitions its
// terms are typed against.
struct Document {
    kernel::Context definitions;
    resource::Certificate certificate;
    std::vector<std::vector<obligations::PlannedChunk>> plan;
    std::expected<obligations::ProducedCertificate, std::string> produced = std::unexpected("not produced");

    [[nodiscard]] resource::Verdict check() const {
        resource::Evidence evidence;
        evidence.digest = kDigest;
        evidence.context = &definitions;
        return resource::check(certificate, evidence);
    }
};

std::vector<std::vector<obligations::PlannedChunk>> plan_of(const clangbridge::ResourceProgram& lowered) {
    std::vector<std::vector<obligations::PlannedChunk>> plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            entry.push_back(obligations::PlannedChunk{object.region, object.state, object.version});
        }
    }
    return plan;
}

// The certificate of `program`, produced from `plan`.
void produce(Document& document, resource::Function program) {
    program.contract.implementation = "sha256:test";
    document.certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), "c++ x86_64 memory-safe", kDigest};
    document.certificate.functions.clear();
    document.certificate.functions.push_back(resource::FunctionCertificate{std::move(program), {}, {}});
    document.produced =
        obligations::produce_certificate(document.certificate, document.definitions, 0, document.plan, 0);
}

void produce(Document& document, const clangbridge::ResourceProgram& lowered) {
    document.plan = plan_of(lowered);
    produce(document, lowered.program);
}

void expect_checked(const Lowered& lowered, std::string_view name, std::string_view standard, int line) {
    Document document;
    produce(document, program_of(lowered, name));
    if (!document.produced) {
        testing::fail(__FILE__, line,
                      "'" + std::string(name) + "' in " + std::string(standard) +
                          " has no certificate: " + document.produced.error());
    }
    if (!document.produced->obligations.empty()) {
        testing::fail(__FILE__, line,
                      "'" + std::string(name) + "' in " + std::string(standard) + " owes evidence obligations");
    }
    const resource::Verdict verdict = document.check();
    if (verdict.assurance != resource::Assurance::Checked || !verdict.assumptions.empty()) {
        testing::fail(__FILE__, line,
                      "'" + std::string(name) + "' in " + std::string(standard) +
                          " is not checked: " + verdict.refusal);
    }
}

void expect_refused(const std::expected<obligations::ProducedCertificate, std::string>& produced, std::string_view rule,
                    std::string_view what, int line) {
    if (produced) {
        testing::fail(__FILE__, line, std::string(what) + " was given a certificate");
    } else if (produced.error().find(rule) == std::string::npos) {
        testing::fail(__FILE__, line, std::string(what) + " was refused otherwise: " + produced.error());
    }
}

void expect_rejected(const resource::Verdict& verdict, std::string_view rule, std::string_view what, int line) {
    if (verdict.assurance != resource::Assurance::Rejected) {
        testing::fail(__FILE__, line, std::string(what) + " was not rejected");
    } else if (verdict.refusal.find(rule) == std::string::npos) {
        testing::fail(__FILE__, line, std::string(what) + " was rejected otherwise: " + verdict.refusal);
    }
}

// `program` without node `removed`: every edge to a later node renumbered.
resource::Function without(resource::Function program, std::size_t removed) {
    program.nodes.erase(program.nodes.begin() + static_cast<std::ptrdiff_t>(removed));
    for (resource::Node& node : program.nodes) {
        for (resource::Edge& edge : node.edges) {
            if (edge.target > removed) {
                --edge.target;
            }
        }
    }
    return program;
}

// The certificate of a good program with `operation` put after node
// `after`, its input the state the good certificate gives the node that
// followed, taking the chunk `taken` picks there: a certificate made for the
// bad program anyway, which `check` decides.
template <typename Pick>
resource::Verdict spliced(const Document& good, std::size_t after, const resource::Operation& operation,
                          std::size_t logical, Pick taken) {
    Document bad;
    bad.certificate = good.certificate;
    auto& function = bad.certificate.functions[0];
    auto& program = function.program;
    for (std::size_t added = 0; added < logical; ++added) {
        program.logical.push_back(program.logical.front());
    }
    const auto added = static_cast<std::uint32_t>(program.nodes.size());
    const std::uint32_t next = program.nodes[after].edges.front().target;
    program.nodes.push_back(resource::Node{operation, {resource::Edge{resource::EdgeKind::Normal, next}}});
    program.nodes[after].edges.front().target = added;
    const resource::NodeState input = function.nodes[next].input;
    function.nodes.push_back(resource::NodeProof{input, {}, taken(input.resources), std::nullopt});
    function.edges.push_back(resource::EdgeProof{added, 0, false, {}, {}});
    return bad.check();
}

template <typename Op> std::size_t first_of(const resource::Function& program, std::size_t from = 0) {
    for (std::size_t index = from; index < program.nodes.size(); ++index) {
        if (std::holds_alternative<Op>(program.nodes[index].operation)) {
            return index;
        }
    }
    testing::fail(__FILE__, __LINE__, "the program has no such operation");
    return 0;
}

const char* const kKeeps = "verified int keeps(int a)\n"
                           "{\n"
                           "    int b = a;\n"
                           "    return b;\n"
                           "}\n";

} // namespace

// Straight bodies, updates, branches whose routes write different versions,
// an object initialized on one route only and written after the meeting,
// conditions whose operands are read only where they are evaluated, and
// loops whose heads join the versions every iteration leaves. Their
// arithmetic is unsigned, so it owes no definedness (MEM-063).
CPPL_TEST(every_lowered_body_that_is_memory_defined_is_checked) {
    const char* const source = "verified unsigned sum(unsigned a, unsigned b)\n"
                               "{\n"
                               "    unsigned c = a + b;\n"
                               "    return c;\n"
                               "}\n"
                               "verified void set()\n"
                               "{\n"
                               "    int x;\n"
                               "    int y{};\n"
                               "    x = 3;\n"
                               "}\n"
                               "verified unsigned bump(unsigned a)\n"
                               "{\n"
                               "    a += 2u;\n"
                               "    ++a;\n"
                               "    a--;\n"
                               "    a;\n"
                               "    return a;\n"
                               "}\n"
                               "verified int pick(int a)\n"
                               "{\n"
                               "    int r = 0;\n"
                               "    if (a > 0) {\n"
                               "        int t = a;\n"
                               "        r = t;\n"
                               "    } else\n"
                               "        r = 1;\n"
                               "    return r;\n"
                               "}\n"
                               "verified int later(int a)\n"
                               "{\n"
                               "    int x;\n"
                               "    if (a > 0)\n"
                               "        x = 1;\n"
                               "    x = 2;\n"
                               "    return x;\n"
                               "}\n"
                               "verified int both(int a, int b)\n"
                               "{\n"
                               "    if (a > 0 && (b > 0 || !(a < b)))\n"
                               "        return 1;\n"
                               "    return 0;\n"
                               "}\n"
                               "verified unsigned count(unsigned n)\n"
                               "{\n"
                               "    unsigned total = 0u;\n"
                               "    unsigned i = 0u;\n"
                               "    while (i < n) {\n"
                               "        unsigned step = i;\n"
                               "        i = i + 1u;\n"
                               "        if (step > 100u)\n"
                               "            break;\n"
                               "        if (step > 50u)\n"
                               "            continue;\n"
                               "        total = total + step;\n"
                               "    }\n"
                               "    return total;\n"
                               "}\n"
                               "verified unsigned steps(unsigned n)\n"
                               "{\n"
                               "    unsigned total = 0u;\n"
                               "    for (unsigned i = 0u; i < n; ++i) {\n"
                               "        unsigned twice = i + i;\n"
                               "        total += twice;\n"
                               "    }\n"
                               "    for (;;)\n"
                               "        break;\n"
                               "    return total;\n"
                               "}\n"
                               "verified unsigned again(unsigned n)\n"
                               "{\n"
                               "    unsigned k = n;\n"
                               "    do {\n"
                               "        k = k - 1u;\n"
                               "    } while (k > 0u);\n"
                               "    return k;\n"
                               "}\n"
                               "verified void spin()\n"
                               "{\n"
                               "    while (true) {\n"
                               "        int x = 1;\n"
                               "        if (x > 0)\n"
                               "            break;\n"
                               "    }\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name :
             {"sum", "set", "bump", "pick", "later", "both", "count", "steps", "again", "spin"}) {
            expect_checked(*lowered, name, standard, __LINE__);
        }
    }
}

// A read of an object with no value is refused by the read's rule: one with
// no initializer, one read in its own initializer, before its object begins,
// and one initialized on one route only, read where the routes meet.
CPPL_TEST(a_read_of_an_object_with_no_value_is_refused) {
    const char* const source = "verified int unset()\n"
                               "{\n"
                               "    int x;\n"
                               "    return x;\n"
                               "}\n"
                               "verified int itself()\n"
                               "{\n"
                               "    int x = x + 1;\n"
                               "    return x;\n"
                               "}\n"
                               "verified int sometimes(int a)\n"
                               "{\n"
                               "    int x;\n"
                               "    if (a > 0)\n"
                               "        x = 1;\n"
                               "    return x;\n"
                               "}\n";
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(source, standard);
        for (const std::string_view name : {"unset", "itself", "sometimes"}) {
            Document document;
            produce(document, program_of(*lowered, name));
            expect_refused(document.produced, "MEM-011", name, __LINE__);
        }
    }
}

// The certificate of a good program, with the program changed under it, is
// rejected by the checker: a local whose object begins with no value, whose
// read is then refused when the changed program is produced for; and a local
// released as if `new` had made it, the mismatched deletion of automatic
// storage.
CPPL_TEST(a_certificate_whose_program_was_changed_is_rejected) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kKeeps, standard);
        const auto& good = program_of(*lowered, "keeps");

        Document indeterminate;
        produce(indeterminate, good);
        CPPL_CHECK(indeterminate.produced.has_value());
        auto& program = indeterminate.certificate.functions[0].program;
        const std::size_t local = first_of<resource::Begin>(program, first_of<resource::Begin>(program) + 1);
        std::get<resource::Begin>(program.nodes[local].operation).established = resource::ObjectState::Indeterminate;
        // The certificate states what the good program's beginning leaves,
        // which the changed one does not; produced for the changed program,
        // the read is refused.
        expect_rejected(indeterminate.check(), "MEM-018", "a local begun with no value", __LINE__);
        Document unread;
        unread.plan = indeterminate.plan;
        produce(unread, program);
        expect_refused(unread.produced, "MEM-011", "a read of a local begun with no value", __LINE__);

        Document deleted;
        produce(deleted, good);
        CPPL_CHECK(deleted.produced.has_value());
        auto& changed = deleted.certificate.functions[0].program;
        std::get<resource::Release>(changed.nodes[first_of<resource::Release>(changed)].operation).form =
            resource::ReleaseForm::DeleteScalar;
        expect_rejected(deleted.check(), "MEM-012", "a local released by `delete`", __LINE__);
    }
}

// Programs built from a good one with one operation added or taken away get
// no certificate from the checker's rules: a local's storage released twice,
// its object read after its lifetime ended, and its storage left unreleased
// at the return. The first two, given a certificate anyway, are rejected by
// `check`.
CPPL_TEST(a_double_release_a_use_after_end_and_a_leak_get_no_certificate) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kKeeps, standard);
        const auto& good = program_of(*lowered, "keeps");
        const resource::Function& base = good.program;
        const auto plan = plan_of(good);
        const std::size_t release = first_of<resource::Release>(base);
        const std::size_t end = release - 1;
        CPPL_CHECK(std::holds_alternative<resource::End>(base.nodes[end].operation));

        // The release done twice: a second one follows the first.
        Document twice;
        twice.plan = plan;
        resource::Function released = base;
        const auto again = static_cast<std::uint32_t>(released.nodes.size());
        released.nodes.push_back(resource::Node{released.nodes[release].operation, released.nodes[release].edges});
        released.nodes[release].edges = {resource::Edge{resource::EdgeKind::Normal, again}};
        twice.plan.push_back(plan[released.nodes[again].edges.front().target]);
        produce(twice, released);
        // Nothing of the region is held any more for the second release.
        expect_refused(twice.produced, "MEM-013", "a local released twice", __LINE__);
        Document kept;
        produce(kept, good);
        CPPL_CHECK(kept.produced.has_value());
        const auto first_chunk = [](const resource::ResourceState&) {
            return std::uint32_t{0};
        };
        expect_rejected(spliced(kept, release, base.nodes[release].operation, 0, first_chunk), "MEM-013",
                        "a certificate for a local released twice", __LINE__);

        // A read through the object's pointer after its end.
        Document after;
        after.plan = plan;
        resource::Function read_late = base;
        const auto& ended = std::get<resource::End>(read_late.nodes[end].operation);
        const auto late = static_cast<std::uint32_t>(read_late.nodes.size());
        read_late.logical.push_back(read_late.logical.front());
        read_late.logical.push_back(read_late.logical.front());
        const auto target = static_cast<std::uint32_t>(read_late.logical.size() - 2);
        read_late.nodes.push_back(
            resource::Node{resource::Read{resource::LogicalVar{target}, resource::LogicalVar{target + 1}, ended.pointer,
                                          1, ended.version},
                           read_late.nodes[end].edges});
        read_late.nodes[end].edges = {resource::Edge{resource::EdgeKind::Normal, late}};
        after.plan.push_back(plan[release]);
        produce(after, read_late);
        expect_refused(after.produced, "MEM-013", "a read after the lifetime ended", __LINE__);
        const auto absent = [](const resource::ResourceState& state) {
            for (std::uint32_t index = 0; index < state.chunks.size(); ++index) {
                if (state.chunks[index].state == resource::ObjectState::Absent) {
                    return index;
                }
            }
            return std::uint32_t{0};
        };
        expect_rejected(spliced(kept, end, read_late.nodes[late].operation, 2, absent), "MEM-013",
                        "a certificate for a read after the lifetime ended", __LINE__);

        // The storage left unreleased: the release taken away, the end goes
        // straight on.
        Document leak;
        leak.plan = plan;
        leak.plan.erase(leak.plan.begin() + static_cast<std::ptrdiff_t>(release));
        produce(leak, without(base, release));
        expect_refused(leak.produced, "MEM-019", "a local left unreleased", __LINE__);
    }
}

// MEM-012, MEM-020. Both routes bring the persistent pointer fact for
// the same released local. Intersection alone would keep that fact.
// The meeting retains only the regions that its plan still names.
CPPL_TEST(a_meeting_keeps_designations_only_for_live_regions) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int joined(int a)\n"
                                   "{\n"
                                   "    { int gone = 1; }\n"
                                   "    int r = 0;\n"
                                   "    if (a > 0) r = 1;\n"
                                   "    return r;\n"
                                   "}\n",
                                   standard);
        Document document;
        produce(document, program_of(*lowered, "joined"));
        CPPL_CHECK(document.produced.has_value());
        CPPL_CHECK(document.check().assurance == resource::Assurance::Checked);
        const auto& function = document.certificate.functions.front();
        const auto branch = first_of<resource::Branch>(function.program);
        const auto meeting = first_of<resource::Read>(function.program, branch);
        const auto& live = document.plan.at(meeting);
        const auto belongs = [&](const auto& fact) {
            return std::ranges::any_of(live, [&](const auto& chunk) { return chunk.region == fact.region; });
        };
        const auto& before = function.nodes.at(branch).input.resources;
        const auto& joined = function.nodes.at(meeting).input.resources;
        CPPL_CHECK(!std::ranges::all_of(before.provenance, belongs));
        CPPL_CHECK(!joined.provenance.empty());
        CPPL_CHECK(std::ranges::all_of(joined.provenance, belongs));
        CPPL_CHECK(std::ranges::all_of(joined.extents, belongs));
    }
}

// What the producer cannot follow it refuses, rather than guessing: a plan
// without an entry for each node, a meeting whose plan names other objects
// than arrive there, an edge to no node, and a node no edge reaches.
CPPL_TEST(a_plan_or_program_the_producer_cannot_follow_is_refused) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int pick(int a)\n"
                                   "{\n"
                                   "    int r = 0;\n"
                                   "    if (a > 0)\n"
                                   "        r = 1;\n"
                                   "    return r;\n"
                                   "}\n",
                                   standard);
        const auto& good = program_of(*lowered, "pick");
        const resource::Function& base = good.program;

        Document short_plan;
        short_plan.plan = plan_of(good);
        short_plan.plan.pop_back();
        produce(short_plan, base);
        expect_refused(short_plan.produced, "one entry for each node", "a plan short of a node", __LINE__);

        // The return's node is where the two routes meet.
        Document other_objects;
        other_objects.plan = plan_of(good);
        const std::size_t meeting = first_of<resource::Read>(base, first_of<resource::Branch>(base));
        CPPL_CHECK(!other_objects.plan[meeting].empty());
        other_objects.plan[meeting].pop_back();
        produce(other_objects, base);
        expect_refused(other_objects.produced, "are not the chunks that arrive there",
                       "a meeting planned with an object fewer", __LINE__);

        Document nowhere;
        nowhere.plan = plan_of(good);
        resource::Function astray = base;
        astray.nodes.front().edges.front().target = static_cast<std::uint32_t>(astray.nodes.size());
        produce(nowhere, astray);
        expect_refused(nowhere.produced, "leads to no node", "an edge to no node", __LINE__);

        Document unreached;
        unreached.plan = plan_of(good);
        unreached.plan.emplace_back();
        resource::Function stray = base;
        stray.nodes.push_back(resource::Node{resource::Return{}, {}});
        produce(unreached, stray);
        expect_refused(unreached.produced, "is reached by no edge", "a node no edge reaches", __LINE__);
    }
}
