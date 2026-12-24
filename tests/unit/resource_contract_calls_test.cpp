// Pointer parameters and resource contracts under the memory safety profile
// (SPEC.md MEM-019, MEM-030 to MEM-033, MEM-059).
//
// Each function's summary is the one `lower_resource_contract` gives its
// clauses, keyed by its USR, and the lowering is given those summaries. The
// lowered functions are certified together in one document by the producer
// and checked by the independent checker: reads and writes through
// `readable` and `writable` parameters, `&` of a local passed to a `writable`
// parameter and the local written and read afterwards, a local pointer
// passed on, a share passed on, `nullptr` passed to a guarded parameter and a
// call on a route that meets another are Checked with no assumption. Their
// twins are refused by the checker's own rules: a write through a share, an
// access through a parameter no clause names, an access of a guarded
// parameter no null test opened, a pointer passed after its object's lifetime
// ended, a share passed where the whole is taken, one local passed for two
// `writable` parameters, and a read of a local a `writable` call left
// indeterminate. What the lowering does not model is refused by name. Each
// case runs in C++17, C++20, C++23 and C++26.
//
// A function that takes an object `writable` and gives back only `readable`
// is Checked too: the certificate halves the permission on the edge into each
// exit and gives up the other half, and the caller holds the share. Its twins,
// written out under `tests/fixtures/negative/resource_contract_calls`, are
// refused by the checker: contents never written given back as initialized, a
// write through the share, a second call that takes the whole, and the return
// of a function whose local was passed.
//
// The compile's gate certifies a function against a contract only as the
// summary the compile derived from its verified definition, and only where
// its runtime definition stands where that definition does; any other
// contract, and a summary tied to another place, is refused.
//
// SPEC: MEM-019, MEM-030, MEM-031, MEM-032, MEM-033, MEM-059

#include "cppl/automation/evidence.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/kernel/version.hpp"
#include "cppl/obligations/resource_certificate.hpp"
#include "cppl/obligations/resource_contract.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/check.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/terms.hpp"
#include "cppl/resource/version.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "resource_contracts.hpp"
#include "resource_gate.hpp"
#include "resource_lowering.hpp"

#include <array>
#include <clang-c/CXErrorCode.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <filesystem>
#include <fstream>
#include <initializer_list>
#include <map>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl;

namespace {

constexpr std::array<std::string_view, 4> kStandards{"c++17", "c++20", "c++23", "c++26"};
const std::string kDigest(64, 'a');
const std::string kImplementation = "sha256:test";
const std::string kConfiguration = "x86_64-unknown-linux-gnu;c++;memory-safe";

using Kind = obligations::ResourceClauseKind;
using Plan = std::vector<std::vector<obligations::PlannedChunk>>;

// A clause of one kind over pointer parameter `parameter`, guarded or not.
obligations::ResourceClause clause(Kind kind, std::uint32_t parameter, bool guarded = false) {
    obligations::ResourceClause made;
    made.kind = kind;
    made.pointers = {obligations::ResourcePointer{false, parameter}};
    made.guarded = guarded;
    return made;
}

struct Contract {
    std::string_view function;
    std::uint32_t pointers = 0;
    std::vector<obligations::ResourceClause> pre;
    std::vector<obligations::ResourceClause> post;
};

// A unit parsed by Clang, its functions found by name.
class Unit {
  public:
    Unit(std::string_view source, std::string_view standard) : text_(source) {
        index_ = clang_createIndex(0, 0);
        const std::string flag = "-std=" + std::string(standard);
        const std::array<const char*, 2> arguments{"-xc++", flag.c_str()};
        CXUnsavedFile file{"main.cpp", text_.data(), static_cast<unsigned long>(text_.size())};
        if (clang_parseTranslationUnit2(index_, "main.cpp", arguments.data(), static_cast<int>(arguments.size()), &file,
                                        1, CXTranslationUnit_None, &unit_) != CXError_Success) {
            unit_ = nullptr;
        }
    }
    ~Unit() {
        if (unit_ != nullptr) {
            clang_disposeTranslationUnit(unit_);
        }
        clang_disposeIndex(index_);
    }
    Unit(const Unit&) = delete;
    Unit& operator=(const Unit&) = delete;

    [[nodiscard]] CXCursor function(std::string_view name) const {
        struct Search {
            std::string_view name;
            CXCursor found = clang_getNullCursor();
        } search{name};
        clang_visitChildren(
            clang_getTranslationUnitCursor(unit_),
            [](CXCursor cursor, CXCursor, CXClientData data) {
                auto* wanted = static_cast<Search*>(data);
                CXString spelling = clang_getCursorSpelling(cursor);
                const bool named = wanted->name == clang_getCString(spelling);
                clang_disposeString(spelling);
                if (clang_getCursorKind(cursor) == CXCursor_FunctionDecl && named &&
                    clang_isCursorDefinition(cursor) != 0) {
                    wanted->found = cursor;
                    return CXChildVisit_Break;
                }
                return CXChildVisit_Continue;
            },
            &search);
        if (clang_Cursor_isNull(search.found) != 0) {
            testing::fail(__FILE__, __LINE__, "no definition of '" + std::string(name) + "'");
        }
        return search.found;
    }

    [[nodiscard]] std::string usr(std::string_view name) const {
        CXString spelled = clang_getCursorUSR(function(name));
        std::string text = clang_getCString(spelled);
        clang_disposeString(spelled);
        return text;
    }

  private:
    std::string text_;
    CXIndex index_ = nullptr;
    CXTranslationUnit unit_ = nullptr;
};

// The summaries the contracts state, keyed by USR.
clangbridge::detail::ResourceSummaries summaries_of(const Unit& unit, const std::vector<Contract>& contracts) {
    clangbridge::detail::ResourceSummaries summaries;
    for (const Contract& contract : contracts) {
        obligations::ResourceContract stated;
        stated.symbol = unit.usr(contract.function);
        stated.pointer_strides.assign(contract.pointers, 1);
        const CXType result = clang_getCursorResultType(unit.function(contract.function));
        if (clang_getCanonicalType(result).kind != CXType_Void) {
            const auto scalar = clangbridge::detail::resource_scalar(result);
            if (!scalar) {
                testing::fail(__FILE__, __LINE__, "a result the test does not model");
            }
            stated.logical_result = kernel::Type{*scalar};
        }
        stated.preconditions = contract.pre;
        stated.postconditions = contract.post;
        auto lowered = obligations::lower_resource_contract(stated);
        if (!lowered) {
            testing::fail(__FILE__, __LINE__,
                          "contract of '" + std::string(contract.function) + "' refused: " + lowered.error().rule +
                              ": " + lowered.error().message);
        }
        summaries.emplace(stated.symbol, std::move(*lowered));
    }
    return summaries;
}

using Program = std::expected<clangbridge::ResourceProgram, clangbridge::ResourceRefusal>;

Program lower(const Unit& unit, std::string_view name, const clangbridge::detail::ResourceSummaries& summaries) {
    return clangbridge::detail::lower_contracted_resource_program(unit.function(name), unit.usr(name), {}, summaries);
}

// The plan the compile's gate gives a lowered program: guarded objects are
// held by no chunk, an array's runs are chunks of their own.
Plan plan_of(const clangbridge::ResourceProgram& lowered) {
    Plan plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            if (object.guarded) {
                continue;
            }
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

// The functions named, lowered with the summaries and certified in one
// document: the first refusal of the lowering or the producer, by function,
// or the checker's verdict.
struct Outcome {
    std::string refused; // "name: why", empty where every function was produced
    std::optional<resource::Verdict> verdict;
};

Outcome certify(const Unit& unit, const clangbridge::detail::ResourceSummaries& summaries,
                const std::vector<std::string_view>& names) {
    Outcome outcome;
    kernel::Context definitions;
    resource::Certificate certificate;
    certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), kConfiguration, kDigest};
    std::vector<Plan> plans;
    for (const std::string_view name : names) {
        auto lowered = lower(unit, name, summaries);
        if (!lowered) {
            outcome.refused = std::string(name) + ": " + lowered.error().rule + ": " + lowered.error().message;
            return outcome;
        }
        resource::Function function = lowered->program;
        function.contract.implementation = kImplementation;
        for (resource::Callee& callee : function.callees) {
            callee.implementation = kImplementation;
        }
        certificate.functions.push_back(resource::FunctionCertificate{std::move(function), {}, {}});
        plans.push_back(plan_of(*lowered));
    }
    // Each owed obligation is proven by the automation and the kernel, as
    // the compile's gate proves it, and cited by its position.
    resource::Evidence evidence;
    evidence.digest = kDigest;
    evidence.context = &definitions;
    for (std::size_t index = 0; index < plans.size(); ++index) {
        const auto first = static_cast<std::uint32_t>(evidence.obligations.size());
        auto produced = obligations::produce_certificate(certificate, definitions, index, plans[index], first);
        if (!produced) {
            outcome.refused = std::string(names[index]) + ": " + produced.error();
            return outcome;
        }
        for (const kernel::Proposition& goal : produced->obligations) {
            const auto candidate = automation::propose(definitions, goal);
            bool proven = false;
            if (candidate) {
                const auto checked = kernel::check(definitions, goal, candidate->proof, kernel::CoreLimits{});
                proven = checked && checked->matches_context(definitions) && checked->proposition() == goal;
            }
            if (!proven) {
                outcome.refused =
                    std::string(names[index]) + ": an obligation no proof was found for: " + kernel::describe(goal);
                return outcome;
            }
            evidence.obligations.push_back(resource::EvidenceEntry{goal, resource::EvidenceEntry::Status::Proven, {}});
        }
    }
    outcome.verdict = resource::check(certificate, evidence);
    return outcome;
}

void expect_checked(const Outcome& outcome, std::string_view standard, int line) {
    if (!outcome.verdict.has_value()) {
        testing::fail(__FILE__, line, "refused in " + std::string(standard) + ": " + outcome.refused);
        return;
    }
    if (outcome.verdict->assurance != resource::Assurance::Checked || !outcome.verdict->assumptions.empty()) {
        testing::fail(__FILE__, line, "not checked in " + std::string(standard) + ": " + outcome.verdict->refusal);
    }
}

// Refused while `function` was produced, by a rule of the checker the
// producer applied (`derive_node`, `derive_edge`, `arrive`): never accepted.
void expect_refused(const Outcome& outcome, std::string_view function, std::string_view says, std::string_view standard,
                    int line) {
    const std::string prefix = std::string(function) + ": ";
    if (outcome.refused.rfind(prefix, 0) != 0 || outcome.refused.find(says) == std::string::npos) {
        testing::fail(__FILE__, line,
                      "'" + std::string(function) + "' in " + std::string(standard) + " was not refused for '" +
                          std::string(says) + "': " + (outcome.refused.empty() ? "it was produced" : outcome.refused));
    }
}

// Callees with resource contracts, and the contracts they state.
constexpr std::string_view kCallees = "int get(int* p) { return *p; }\n"
                                      "void put(int* p) { *p = 5; }\n"
                                      "int maybe(int* p) {\n"
                                      "    if (p != nullptr) {\n"
                                      "        return 1;\n"
                                      "    }\n"
                                      "    return 0;\n"
                                      "}\n"
                                      "void two(int* a, int* b) {\n"
                                      "    *a = 1;\n"
                                      "    *b = 2;\n"
                                      "}\n";

std::vector<Contract> callee_contracts() {
    return {
        Contract{"get", 1, {clause(Kind::Readable, 0)}, {clause(Kind::Readable, 0)}},
        Contract{"put", 1, {clause(Kind::Writable, 0)}, {clause(Kind::Writable, 0)}},
        Contract{"maybe", 1, {clause(Kind::Readable, 0, true)}, {}},
        Contract{"two",
                 2,
                 {clause(Kind::Writable, 0), clause(Kind::Writable, 1)},
                 {clause(Kind::Writable, 0), clause(Kind::Writable, 1)}},
    };
}

const std::vector<std::string_view> kCalleeNames{"get", "put", "maybe", "two"};

std::vector<std::string_view> with_callees(std::initializer_list<std::string_view> names) {
    std::vector<std::string_view> all = kCalleeNames;
    all.insert(all.end(), names.begin(), names.end());
    return all;
}

} // namespace

// A function's own certificate meets its contract: a read through a share
// given back, a write through the whole given back indeterminate, and a
// guarded share the null test opens given up on both routes.
CPPL_TEST(a_function_with_pointer_parameters_meets_its_contract) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(kCallees, standard);
        const auto summaries = summaries_of(unit, callee_contracts());
        expect_checked(certify(unit, summaries, kCalleeNames), standard, __LINE__);
    }
}

// Callers instantiate the callee's summary from what they hold: `&` of a
// local passed for a share and for the whole, the local written and read
// afterwards; a local pointer passed; a share passed on; `nullptr` passed to
// a guarded parameter; a call on a route that meets another.
CPPL_TEST(callers_pass_what_the_callee_takes) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(std::string(kCallees) + "int reads() {\n"
                                                "    int x = 1;\n"
                                                "    int v = get(&x);\n"
                                                "    x = 2;\n"
                                                "    return v;\n"
                                                "}\n"
                                                "int writes() {\n"
                                                "    int x = 0;\n"
                                                "    put(&x);\n"
                                                "    x = 3;\n"
                                                "    return x;\n"
                                                "}\n"
                                                "int through() {\n"
                                                "    int x = 4;\n"
                                                "    int* q = &x;\n"
                                                "    return get(q);\n"
                                                "}\n"
                                                "int passes(int* p) { return get(p); }\n"
                                                "int none() { return maybe(nullptr); }\n"
                                                "int branch(int c) {\n"
                                                "    int x = 1;\n"
                                                "    if (c > 0) {\n"
                                                "        put(&x);\n"
                                                "        x = 2;\n"
                                                "    }\n"
                                                "    return get(&x);\n"
                                                "}\n",
                        standard);
        std::vector<Contract> contracts = callee_contracts();
        contracts.push_back(Contract{"passes", 1, {clause(Kind::Readable, 0)}, {clause(Kind::Readable, 0)}});
        const auto summaries = summaries_of(unit, contracts);
        expect_checked(
            certify(unit, summaries, with_callees({"reads", "writes", "through", "passes", "none", "branch"})),
            standard, __LINE__);
    }
}

// A guarded parameter is read and written on the route its null test opens:
// the contract states the guard's place within its object, which a caller
// meets from its own provenance, or, passing `nullptr`, by binding the
// guard's ghosts to one element at offset 0 (MEM-031, MEM-059).
CPPL_TEST(a_guarded_parameter_is_accessed_under_its_null_test) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(std::string(kCallees) + "int guarded_read(int* p) {\n"
                                                "    if (p != nullptr) {\n"
                                                "        return *p;\n"
                                                "    }\n"
                                                "    return 0;\n"
                                                "}\n"
                                                "void guarded_write(int* p) {\n"
                                                "    if (nullptr != p) {\n"
                                                "        *p = 3;\n"
                                                "        return;\n"
                                                "    }\n"
                                                "}\n"
                                                "int relay(int* p) { return guarded_read(p); }\n"
                                                "int empty() {\n"
                                                "    guarded_write(nullptr);\n"
                                                "    return guarded_read(nullptr);\n"
                                                "}\n"
                                                "int lent(int* p) { return guarded_read(p); }\n",
                        standard);
        std::vector<Contract> contracts = callee_contracts();
        contracts.push_back(Contract{"guarded_read", 1, {clause(Kind::Readable, 0, true)}, {}});
        contracts.push_back(Contract{"guarded_write", 1, {clause(Kind::Writable, 0, true)}, {}});
        contracts.push_back(Contract{"relay", 1, {clause(Kind::Readable, 0, true)}, {}});
        contracts.push_back(Contract{"lent", 1, {clause(Kind::Readable, 0)}, {}});
        const auto summaries = summaries_of(unit, contracts);
        expect_checked(
            certify(unit, summaries, with_callees({"guarded_read", "guarded_write", "relay", "empty", "lent"})),
            standard, __LINE__);
    }
}

namespace {

// `seals` takes an object whole and gives back a share of it.
constexpr std::string_view kSeals = "void seals(int* p) { *p = 5; }\n";

Contract takes_whole_gives_share(std::string_view function) {
    return Contract{function, 1, {clause(Kind::Writable, 0)}, {clause(Kind::Readable, 0)}};
}

} // namespace

// A function that takes an object `writable` and gives back only `readable`
// holds the whole of it at its exit: the certificate halves it there and gives
// up the other half, so what the postcondition states is held and the rest is
// given up (MEM-059), on the edge into each exit where it has two. Its caller
// holds the share afterwards: it reads the object, lends the share to a callee
// that takes one, and gives it back in turn.
CPPL_TEST(a_writable_object_is_given_back_as_a_share) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(std::string(kCallees) + std::string(kSeals) +
                            "void seals_either(int* p) {\n"
                            "    *p = 1;\n"
                            "    if (*p > 0) {\n"
                            "        *p = 2;\n"
                            "        return;\n"
                            "    }\n"
                            "    *p = 3;\n"
                            "}\n"
                            "int sealed(int* p) {\n"
                            "    seals(p);\n"
                            "    return *p;\n"
                            "}\n"
                            "int relays(int* p) {\n"
                            "    seals(p);\n"
                            "    return get(p);\n"
                            "}\n",
                        standard);
        std::vector<Contract> contracts = callee_contracts();
        for (const std::string_view function : {"seals", "seals_either", "sealed", "relays"}) {
            contracts.push_back(takes_whole_gives_share(function));
        }
        const auto summaries = summaries_of(unit, contracts);
        expect_checked(certify(unit, summaries, with_callees({"seals", "seals_either", "sealed", "relays"})), standard,
                       __LINE__);
    }
}

namespace {

struct Twin {
    std::string_view function;
    std::string_view source;
    std::vector<Contract> contracts;
    std::string_view says;
};

constexpr std::string_view kNotHeld = "MEM-019: the caller does not hold a chunk the callee requires";

std::vector<Twin> checker_twins() {
    return {
        // A write through a share.
        Twin{"shared_write",
             "int shared_write(int* p) {\n    *p = 1;\n    return 0;\n}\n",
             {Contract{"shared_write", 1, {clause(Kind::Readable, 0)}, {clause(Kind::Readable, 0)}}},
             "MEM-011: node 0: a write needs live objects held whole"},
        // An access through a parameter no clause names.
        Twin{"unstated",
             "int unstated(int* p) { return *p; }\n",
             {Contract{"unstated", 1, {}, {}}},
             "MEM-013: node 0: pointer variable 0 designates nothing the state knows of"},
        // A guarded parameter read with no null test.
        Twin{"untested",
             "int untested(int* p) { return *p; }\n",
             {Contract{"untested", 1, {clause(Kind::Readable, 0, true)}, {}}},
             "MEM-013: node 0: pointer variable 0 designates nothing the state knows of"},
        // A pointer passed after its object's lifetime ended.
        Twin{"stale",
             "int stale() {\n    int* q = nullptr;\n    {\n        int x = 1;\n        q = &x;\n    }\n"
             "    return get(q);\n}\n",
             {},
             kNotHeld},
        // A share passed where the whole is taken.
        Twin{"share_for_whole",
             "int share_for_whole(int* p) {\n    put(p);\n    return 0;\n}\n",
             {Contract{"share_for_whole", 1, {clause(Kind::Readable, 0)}, {clause(Kind::Readable, 0)}}},
             kNotHeld},
        // One local passed for two `writable` parameters.
        Twin{"twice", "int twice() {\n    int x = 0;\n    two(&x, &x);\n    x = 1;\n    return x;\n}\n", {}, kNotHeld},
        // A local read while a `writable` call left it indeterminate: no
        // contract form gives the contents back initialized.
        Twin{"read_after",
             "int read_after() {\n    int x = 0;\n    put(&x);\n    return x;\n}\n",
             {},
             "a read needs initialized objects at the version it reads"},
    };
}

} // namespace

// Each twin of an accepted form is refused by the checker's own rules.
CPPL_TEST(what_the_resources_held_do_not_allow_is_refused_by_the_checker) {
    for (const std::string_view standard : kStandards) {
        for (const Twin& twin : checker_twins()) {
            const Unit unit(std::string(kCallees) + std::string(twin.source), standard);
            std::vector<Contract> contracts = callee_contracts();
            contracts.insert(contracts.end(), twin.contracts.begin(), twin.contracts.end());
            const auto summaries = summaries_of(unit, contracts);
            expect_refused(certify(unit, summaries, with_callees({twin.function})), twin.function, twin.says, standard,
                           __LINE__);
        }
    }
}

namespace {

// A refused twin of a writable object given back as a share: the program
// written out as `tests/fixtures/negative/resource_contract_calls/<function>.cpp`.
struct SealedTwin {
    std::string_view function;
    bool seals;    // whether its program defines and calls `seals`
    bool contract; // whether it takes its own parameter whole and gives back a share
    std::string_view says;
};

// Read from the fixtures beside this file's directory.
std::string written_out(std::string_view function) {
    const std::filesystem::path twins = std::filesystem::path(__FILE__).parent_path().parent_path() / "fixtures" /
                                        "negative" / "resource_contract_calls";
    std::ifstream file(twins / (std::string(function) + ".cpp"));
    std::ostringstream text;
    text << file.rdbuf();
    return text.str();
}

} // namespace

// The twins of a writable object given back as a share. Contents the function
// never wrote are not given back as initialized ones. The caller's share allows
// no write and no second call that takes the whole. And a local whose other
// half a callee gave up cannot have its lifetime ended, so its function is
// left holding the share where it returns.
CPPL_TEST(what_a_share_given_back_does_not_allow_is_refused_by_the_checker) {
    constexpr std::string_view not_the_outcome = "MEM-019: a return does not leave exactly its contract's outcome";
    const std::vector<SealedTwin> twins{
        SealedTwin{"unwritten", false, true, not_the_outcome},
        SealedTwin{"writes_sealed", true, true, "MEM-011: node 1: a write needs live objects held whole"},
        SealedTwin{"seals_twice", true, true, kNotHeld},
        SealedTwin{"local_sealed", true, false, not_the_outcome},
    };
    for (const SealedTwin& twin : twins) {
        const std::string source = written_out(twin.function);
        CPPL_CHECK(!source.empty());
        for (const std::string_view standard : kStandards) {
            const Unit unit(source, standard);
            std::vector<std::string_view> names;
            std::vector<Contract> contracts;
            if (twin.seals) {
                names.emplace_back("seals");
                contracts.push_back(takes_whole_gives_share("seals"));
            }
            names.push_back(twin.function);
            if (twin.contract) {
                contracts.push_back(takes_whole_gives_share(twin.function));
            }
            const auto summaries = summaries_of(unit, contracts);
            expect_refused(certify(unit, summaries, names), twin.function, twin.says, standard, __LINE__);
        }
    }
}

// No version an object holds where a call is given a pointer is named, a
// member's among them (MEM-062): the member's two reads around such a call are
// not known to be equal, so the division by it is not proven defined
// (`tests/fixtures/negative/resource_member_contents/across_call.cpp`). The
// same function without the call is Checked.
// SPEC: MEM-020, MEM-062, MEM-063, MEM-066
CPPL_TEST(a_call_given_a_pointer_leaves_a_members_contents_unknown) {
    const std::filesystem::path twin = std::filesystem::path(__FILE__).parent_path().parent_path() / "fixtures" /
                                       "negative" / "resource_member_contents" / "across_call.cpp";
    std::ifstream file(twin);
    std::ostringstream text;
    text << file.rdbuf();
    const std::string source = text.str();
    CPPL_CHECK(!source.empty());
    constexpr std::string_view without_call = "struct Pair {\n"
                                              "    unsigned a;\n"
                                              "    unsigned b;\n"
                                              "};\n"
                                              "void put(int* p) { *p = 5; }\n"
                                              "unsigned no_call(unsigned x, unsigned d) {\n"
                                              "    Pair t;\n"
                                              "    int y = 0;\n"
                                              "    t.b = d;\n"
                                              "    if (t.b != 0u) {\n"
                                              "        return x / t.b;\n"
                                              "    }\n"
                                              "    return 0u;\n"
                                              "}\n";
    const std::vector<Contract> contracts{Contract{"put", 1, {clause(Kind::Writable, 0)}, {clause(Kind::Writable, 0)}}};
    for (const std::string_view standard : kStandards) {
        const Unit refused(source, standard);
        expect_refused(certify(refused, summaries_of(refused, contracts), {"put", "across_call"}), "across_call",
                       "an obligation no proof was found for", standard, __LINE__);
        const Unit accepted(without_call, standard);
        expect_checked(certify(accepted, summaries_of(accepted, contracts), {"put", "no_call"}), standard, __LINE__);
    }
}

// What the lowering does not model is refused by name (MEM-059).
CPPL_TEST(what_the_lowering_does_not_model_is_refused_by_name) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(std::string(kCallees) + "int unknown(int* p) { return *p; }\n"
                                                "int calls_unknown() {\n"
                                                "    int x = 1;\n"
                                                "    return unknown(&x);\n"
                                                "}\n"
                                                "int sized(int* p) { return *p; }\n"
                                                "int element() {\n"
                                                "    int cells[2] = {1, 2};\n"
                                                "    return get(&cells[1]);\n"
                                                "}\n",
                        standard);
        std::vector<Contract> contracts = callee_contracts();
        obligations::ResourceClause sized = clause(Kind::Readable, 0);
        sized.extents = {resource::integer(2)};
        contracts.push_back(Contract{"sized", 1, {sized}, {}});
        const auto summaries = summaries_of(unit, contracts);
        const auto unknown = lower(unit, "calls_unknown", summaries);
        CPPL_CHECK(!unknown.has_value());
        CPPL_CHECK_EQ(unknown.error().rule, "MEM-059");
        CPPL_CHECK(unknown.error().message.find("whose resource contract the lowering is not given") !=
                   std::string::npos);
        const auto too_big = lower(unit, "sized", summaries);
        CPPL_CHECK(!too_big.has_value());
        CPPL_CHECK_EQ(too_big.error().rule, "MEM-059");
        CPPL_CHECK(too_big.error().message.find("a sized 'readable' or 'writable'") != std::string::npos);
        const auto into_array = lower(unit, "element", summaries);
        CPPL_CHECK(!into_array.has_value());
        CPPL_CHECK_EQ(into_array.error().rule, "MEM-059");
        // Given no summaries, a pointer parameter is refused as before.
        const auto plain = clangbridge::detail::lower_resource_program(unit.function("get"), unit.usr("get"), {});
        CPPL_CHECK(!plain.has_value());
        CPPL_CHECK_EQ(plain.error().rule, "MEM-052");
    }
}

namespace {

// The compile's gate over the functions named, lowered with `summaries`;
// `derived` is what the compile derived of their verified contracts, and
// each runtime definition stands at line 1 + its position.
std::vector<std::expected<void, std::string>> gate(const Unit& unit,
                                                   const clangbridge::detail::ResourceSummaries& summaries,
                                                   const driver::detail::DerivedResourceContracts& derived,
                                                   const std::vector<std::string_view>& names,
                                                   std::vector<Program>& programs) {
    programs.clear();
    programs.reserve(names.size());
    std::vector<driver::detail::RuntimeFunction> functions;
    for (std::size_t index = 0; index < names.size(); ++index) {
        programs.push_back(lower(unit, names[index], summaries));
        const Program& lowered = programs.back();
        functions.push_back(driver::detail::RuntimeFunction{
            lowered ? &*lowered : nullptr, std::string(names[index]),
            source::SourceLocation{"main.cpp", static_cast<std::uint32_t>(index + 1), 1}, unit.usr(names[index]),
            lowered ? std::string() : lowered.error().message});
    }
    return driver::detail::certify_runtime_unit(functions, kDigest, kConfiguration, derived);
}

driver::detail::DerivedResourceContracts derived_of(const Unit& unit,
                                                    const clangbridge::detail::ResourceSummaries& summaries,
                                                    const std::vector<std::string_view>& names) {
    driver::detail::DerivedResourceContracts derived;
    for (std::size_t index = 0; index < names.size(); ++index) {
        const std::string usr = unit.usr(names[index]);
        derived.emplace(usr, driver::detail::DerivedResourceContract{
                                 std::string(names[index]),
                                 source::SourceLocation{"main.cpp", static_cast<std::uint32_t>(index + 1), 1},
                                 summaries.at(usr)});
    }
    return derived;
}

bool refused_for(const std::expected<void, std::string>& result, std::string_view says) {
    return !result.has_value() && result.error().find(says) != std::string::npos;
}

} // namespace

// The gate covers a function with pointer parameters, and its callers, only
// against the summary the compile derived of its verified contract, at the
// place its verified definition stands (MEM-059).
CPPL_TEST(the_gate_certifies_only_the_summary_the_compile_derived) {
    for (const std::string_view standard : kStandards) {
        const Unit unit(std::string(kCallees) + "int reads() {\n"
                                                "    int x = 1;\n"
                                                "    int v = get(&x);\n"
                                                "    x = 2;\n"
                                                "    return v;\n"
                                                "}\n",
                        standard);
        const auto summaries = summaries_of(unit, callee_contracts());
        const std::vector<std::string_view> names{"get", "put", "maybe", "two", "reads"};
        const std::vector<std::string_view> contracted{"get", "put", "maybe", "two"};
        std::vector<Program> programs;

        // Derived and tied: every function and the caller are covered.
        const auto covered = gate(unit, summaries, derived_of(unit, summaries, contracted), names, programs);
        for (std::size_t index = 0; index < names.size(); ++index) {
            CPPL_CHECK(covered[index].has_value());
            if (!covered[index].has_value()) {
                testing::fail(__FILE__, __LINE__,
                              std::string(names[index]) + " in " + std::string(standard) + ": " +
                                  covered[index].error());
            }
        }

        // No derived summary: the program's own contract is an assumption.
        const auto assumed = gate(unit, summaries, {}, names, programs);
        CPPL_CHECK(refused_for(assumed[0], "cannot rest on a contract assumption"));
        CPPL_CHECK(refused_for(assumed[4], "it calls 'get', which is not covered"));

        // Derived of a definition at another place: not this definition's.
        auto moved = derived_of(unit, summaries, contracted);
        moved.at(unit.usr("get")).definition.line = 40;
        const auto elsewhere = gate(unit, summaries, moved, names, programs);
        CPPL_CHECK(refused_for(elsewhere[0], "is not this runtime definition"));
        CPPL_CHECK(elsewhere[1].has_value());
        CPPL_CHECK(refused_for(elsewhere[4], "it calls 'get', which is not covered"));

        // Derived otherwise than the program states it: `put`'s summary in
        // place of `get`'s, so the program states another contract.
        auto other = derived_of(unit, summaries, contracted);
        resource::Summary swapped = summaries.at(unit.usr("put"));
        swapped.symbol = unit.usr("get");
        other.at(unit.usr("get")).summary = swapped;
        const auto mismatched = gate(unit, summaries, other, names, programs);
        CPPL_CHECK(refused_for(mismatched[0], "does not state the summary its verified contract states"));

        // A contract the compile derives no summary of says why.
        auto unmodeled = derived_of(unit, summaries, contracted);
        unmodeled.at(unit.usr("maybe")).summary = std::unexpected(std::string("a sized clause"));
        const auto refused = gate(unit, summaries, unmodeled, names, programs);
        CPPL_CHECK(refused_for(refused[2], "its resource contract is not modeled: a sized clause"));
    }
}
