// Calls between functions of one unit under the memory safety profile (SPEC.md
// MEM-019, MEM-058).
//
// A direct call where MEM-058 admits one is one `Call` node naming its callee
// by its USR, with a fresh logical result for a callee returning a value. The
// functions of a unit are certified together in one document, each call
// checked against its callee's own certificate: a chain of calls is Checked
// with no assumption, by the producer and the independent checker, and by the
// compile's gate. A function calling one that is not covered is not covered,
// naming it, and so is recursion, direct or through others. Every other call
// is refused by name: through a pointer or a reference to a function, of a
// member function, virtual or not, of an overloaded operator, of a builtin, of
// a function the unit does not define, of a variadic function or a template
// specialization, one using a default argument, and one anywhere else in an
// expression. Each case runs in C++17, C++20, C++23 and C++26.
//
// SPEC: MEM-019, MEM-021, MEM-022, MEM-051, MEM-052, MEM-058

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
#include "resource_gate.hpp"
#include "resource_program_test_support.hpp"

#include <cstddef>
#include <cstdint>
#include <expected>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

using namespace cppl;
using namespace resource_program_test;

namespace {

const std::string kDigest(64, 'a');
const std::string kImplementation = "sha256:test";
const std::string kConfiguration = "x86_64-unknown-linux-gnu;c++;memory-safe";

using Plan = std::vector<std::vector<obligations::PlannedChunk>>;

Plan plan_of(const clangbridge::ResourceProgram& lowered) {
    Plan plan;
    for (const auto& live : lowered.live) {
        auto& entry = plan.emplace_back();
        for (const auto& object : live) {
            entry.push_back(obligations::PlannedChunk{object.region, object.state, object.version});
        }
    }
    return plan;
}

// The functions named, in one certificate document, each bound to one
// implementation identity, its callees too.
struct Document {
    kernel::Context definitions;
    resource::Certificate certificate;
    std::vector<Plan> plans;

    [[nodiscard]] resource::Verdict check() const {
        resource::Evidence evidence;
        evidence.digest = kDigest;
        evidence.context = &definitions;
        return resource::check(certificate, evidence);
    }
};

Document document_of(const Lowered& lowered, const std::vector<std::string_view>& names) {
    Document document;
    document.certificate.binding =
        resource::Binding{std::string(resource::kResourceCalculusVersion), std::string(kernel::kKernelVersion),
                          std::string(kernel::kFormalCoreVersion), kConfiguration, kDigest};
    for (const std::string_view name : names) {
        const clangbridge::ResourceProgram& program = program_of(lowered, name);
        resource::Function function = program.program;
        function.contract.implementation = kImplementation;
        for (resource::Callee& callee : function.callees) {
            callee.implementation = kImplementation;
        }
        document.certificate.functions.push_back(resource::FunctionCertificate{std::move(function), {}, {}});
        document.plans.push_back(plan_of(program));
    }
    return document;
}

// Each function's certificate, produced through the checker's own rules; the
// first refusal, or none.
std::expected<void, std::string> produce(Document& document) {
    for (std::size_t index = 0; index < document.plans.size(); ++index) {
        auto produced = obligations::produce_certificate(document.certificate, document.definitions, index,
                                                         document.plans[index], 0);
        if (!produced) {
            return std::unexpected(std::move(produced.error()));
        }
        if (!produced->obligations.empty()) {
            return std::unexpected("function " + std::to_string(index) + " owes evidence obligations");
        }
    }
    return {};
}

void expect_checked(const Lowered& lowered, const std::vector<std::string_view>& names, std::string_view standard,
                    int line) {
    Document document = document_of(lowered, names);
    if (auto produced = produce(document); !produced) {
        testing::fail(__FILE__, line, "no certificate in " + std::string(standard) + ": " + produced.error());
    }
    const resource::Verdict verdict = document.check();
    if (verdict.assurance != resource::Assurance::Checked || !verdict.assumptions.empty()) {
        testing::fail(__FILE__, line, "not checked in " + std::string(standard) + ": " + verdict.refusal);
    }
}

// The compile's gate over the functions named, as profile_domain.cpp puts a
// unit's lowered functions to it.
std::vector<std::expected<void, std::string>> gate(const Lowered& lowered, const std::vector<std::string_view>& names) {
    std::vector<driver::detail::RuntimeFunction> functions;
    for (const std::string_view name : names) {
        functions.push_back(driver::detail::RuntimeFunction{
            &program_of(lowered, name), std::string(name), {}, function_named(lowered, name).usr, {}});
    }
    return driver::detail::certify_runtime_unit(functions, kDigest, kConfiguration);
}

void expect_refusal(const Lowered& lowered, std::string_view name, std::string_view rule, std::string_view says,
                    std::string_view standard, int line) {
    const auto& refused = refusal_of(lowered, name);
    if (refused.rule != rule || refused.message.find(says) == std::string::npos) {
        testing::fail(__FILE__, line,
                      "'" + std::string(name) + "' in " + std::string(standard) +
                          " was refused otherwise: " + refused.rule + ": " + refused.message);
    }
}

const resource::Call& call_at(const resource::Function& program, std::size_t node) {
    const auto* call = std::get_if<resource::Call>(&program.nodes.at(node).operation);
    if (call == nullptr) {
        testing::fail(__FILE__, __LINE__, "node " + std::to_string(node) + " is not a call");
    }
    return *call;
}

std::size_t calls_in(const resource::Function& program) {
    std::size_t count = 0;
    for (const resource::Node& node : program.nodes) {
        count += std::holds_alternative<resource::Call>(node.operation) ? 1 : 0;
    }
    return count;
}

constexpr std::string_view kChain = "verified int leaf(int v)\n"
                                    "{\n"
                                    "    return v;\n"
                                    "}\n"
                                    "verified void touch()\n"
                                    "{\n"
                                    "}\n"
                                    "verified int middle(int v)\n"
                                    "{\n"
                                    "    int x = leaf(v);\n"
                                    "    x = (leaf(x));\n"
                                    "    touch();\n"
                                    "    long wide = leaf(x);\n"
                                    "    return leaf(x);\n"
                                    "}\n"
                                    "verified int top()\n"
                                    "{\n"
                                    "    return middle(3);\n"
                                    "}\n";

} // namespace

// Each place MEM-058 admits a call: a local's initializer, an assignment's
// right operand in parentheses, an expression statement of a `void` callee,
// an initializer converting the result, and a `return` operand. Each is one
// `Call` node after its arguments' reads, naming the callee by its USR, with
// a fresh result and a fresh saved variable, and no logical argument.
CPPL_TEST(a_direct_call_is_one_call_node_naming_its_callee) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kChain, standard);
        const auto& middle = program_of(*lowered, "middle");
        check_well_formed(middle);
        const resource::Function& program = middle.program;
        CPPL_CHECK_EQ(calls_in(program), std::size_t{5});
        CPPL_CHECK_EQ(program.callees.size(), std::size_t{2});
        CPPL_CHECK(program.callees[0].symbol == function_named(*lowered, "leaf").usr);
        CPPL_CHECK(program.callees[1].symbol == function_named(*lowered, "touch").usr);
        CPPL_CHECK(program.callees[0].implementation.empty());
        std::vector<std::uint32_t> callees;
        for (std::size_t node = 0; node < program.nodes.size(); ++node) {
            if (!std::holds_alternative<resource::Call>(program.nodes[node].operation)) {
                continue;
            }
            const resource::Call& call = call_at(program, node);
            callees.push_back(call.callee);
            CPPL_CHECK(call.logical.empty());
            CPPL_CHECK(call.pointers.empty());
            CPPL_CHECK(call.pointer_results.empty());
            CPPL_CHECK_EQ(call.logical_results.size(), call.saved.size());
            if (call.callee == 0) {
                CPPL_CHECK_EQ(call.logical_results.size(), std::size_t{1});
                CPPL_CHECK(call.logical_results[0] != call.saved[0]);
                // The argument's read precedes the call.
                CPPL_CHECK(std::holds_alternative<resource::Read>(program.nodes[node - 1].operation));
            } else {
                CPPL_CHECK(call.logical_results.empty());
            }
            CPPL_CHECK_EQ(program.nodes[node].edges.size(), std::size_t{1});
            CPPL_CHECK(program.nodes[node].edges[0].kind == resource::EdgeKind::Normal);
        }
        CPPL_CHECK(callees == (std::vector<std::uint32_t>{0, 0, 1, 0, 0}));
        const auto& top = program_of(*lowered, "top").program;
        CPPL_CHECK_EQ(calls_in(top), std::size_t{1});
        CPPL_CHECK(top.callees.at(0).symbol == function_named(*lowered, "middle").usr);
    }
}

// A chain of calls, certified in one document: every call is checked against
// its callee's own certificate, so nothing is assumed.
CPPL_TEST(a_chain_of_calls_is_checked_in_one_document) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kChain, standard);
        expect_checked(*lowered, {"leaf", "touch", "middle", "top"}, standard, __LINE__);
        // The callers first: a summary is found by identity wherever it stands.
        expect_checked(*lowered, {"top", "middle", "touch", "leaf"}, standard, __LINE__);
        const auto judged = gate(*lowered, {"leaf", "touch", "middle", "top"});
        CPPL_CHECK_EQ(judged.size(), std::size_t{4});
        for (const auto& result : judged) {
            if (!result) {
                testing::fail(__FILE__, __LINE__, "not covered in " + std::string(standard) + ": " + result.error());
            }
        }
    }
}

// A call where the checker has no summary of its callee is refused by it: a
// document without the callee, and one whose callee is bound to another
// implementation.
CPPL_TEST(a_call_whose_callee_has_no_checked_certificate_is_refused) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kChain, standard);
        Document alone = document_of(*lowered, {"top"});
        const auto produced = produce(alone);
        CPPL_CHECK(!produced.has_value());
        CPPL_CHECK(!produced.has_value() && produced.error().find("MEM-019") != std::string::npos);

        Document good = document_of(*lowered, {"top", "middle", "touch", "leaf"});
        CPPL_CHECK(produce(good).has_value());
        Document missing = good;
        missing.certificate.functions.erase(missing.certificate.functions.begin() + 1);
        const resource::Verdict without = missing.check();
        CPPL_CHECK(without.assurance == resource::Assurance::Rejected);
        CPPL_CHECK(without.refusal.find("MEM-019") != std::string::npos);
        Document rebound = good;
        rebound.certificate.functions[0].program.callees[0].implementation = "sha256:other";
        const resource::Verdict other = rebound.check();
        CPPL_CHECK(other.assurance == resource::Assurance::Rejected);
        CPPL_CHECK(other.refusal.find("MEM-019") != std::string::npos);
    }
}

// Calls inside a loop and a branch, with the result read afterwards: the
// interaction of calls with routes that meet.
CPPL_TEST(calls_on_routes_that_meet_are_checked) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int add(int a, int b)\n"
                                   "{\n"
                                   "    return a;\n"
                                   "}\n"
                                   "verified int sum_to(int n)\n"
                                   "{\n"
                                   "    int total = 0;\n"
                                   "    int i = 0;\n"
                                   "    while (i < n) {\n"
                                   "        total = add(total, i);\n"
                                   "        if (total > 9)\n"
                                   "            break;\n"
                                   "        i = add(i, 1);\n"
                                   "    }\n"
                                   "    if (n > 0) {\n"
                                   "        int last = add(total, n);\n"
                                   "        total = last;\n"
                                   "    }\n"
                                   "    return total;\n"
                                   "}\n",
                                   standard);
        check_well_formed(program_of(*lowered, "sum_to"));
        CPPL_CHECK_EQ(calls_in(program_of(*lowered, "sum_to").program), std::size_t{3});
        expect_checked(*lowered, {"add", "sum_to"}, standard, __LINE__);
    }
}

// A function calling one that is not covered is not covered, and says which,
// through every caller up the chain; a function calling one the gate is not
// given is not covered; recursion through others is refused by name.
CPPL_TEST(a_caller_of_a_function_that_is_not_covered_is_not_covered) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int unread()\n"
                                   "{\n"
                                   "    int x;\n"
                                   "    return x;\n"
                                   "}\n"
                                   "verified int reads()\n"
                                   "{\n"
                                   "    return unread();\n"
                                   "}\n"
                                   "verified int outer()\n"
                                   "{\n"
                                   "    int y = reads();\n"
                                   "    return y;\n"
                                   "}\n"
                                   "verified int fine()\n"
                                   "{\n"
                                   "    return 1;\n"
                                   "}\n",
                                   standard);
        const auto judged = gate(*lowered, {"unread", "reads", "outer", "fine"});
        CPPL_CHECK_EQ(judged.size(), std::size_t{4});
        CPPL_CHECK(!judged[0].has_value());
        CPPL_CHECK(!judged[1].has_value() &&
                   judged[1].error().starts_with("it calls 'unread', which is not covered: resource certificate"));
        CPPL_CHECK(!judged[2].has_value() && judged[2].error().starts_with("it calls 'reads', which is not covered: "
                                                                           "it calls 'unread'"));
        CPPL_CHECK(judged[3].has_value());

        // The callee is not among the functions the gate is given.
        const auto partial = gate(*lowered, {"reads", "fine"});
        CPPL_CHECK(!partial[0].has_value() &&
                   partial[0].error().find("does not define as a runtime definition") != std::string::npos);
        CPPL_CHECK(partial[1].has_value());
        // The callee is given with no program, and why.
        std::vector<driver::detail::RuntimeFunction> functions{
            {nullptr, "unread", {}, function_named(*lowered, "unread").usr, "its runtime operations are not modeled"},
            {&program_of(*lowered, "reads"), "reads", {}, function_named(*lowered, "reads").usr, {}}};
        const auto unmodeled = driver::detail::certify_runtime_unit(functions, kDigest, kConfiguration);
        CPPL_CHECK(!unmodeled[1].has_value() &&
                   unmodeled[1].error() ==
                       "it calls 'unread', which is not covered: its runtime operations are not modeled");
        // A program that names another definition is not covered.
        functions[1].symbol = function_named(*lowered, "fine").usr;
        const auto misnamed = driver::detail::certify_runtime_unit(functions, kDigest, kConfiguration);
        CPPL_CHECK(!misnamed[1].has_value() && misnamed[1].error() == "the resource program names another definition");
        // A digest that is not one is no identity, and covers nothing.
        const auto unbound = driver::detail::certify_runtime_unit(functions, "not-a-digest", kConfiguration);
        CPPL_CHECK(!unbound[0].has_value() && !unbound[1].has_value());

        const auto cycle = lower("verified int odd(int n);\n"
                                 "verified int even(int n)\n"
                                 "{\n"
                                 "    return odd(n);\n"
                                 "}\n"
                                 "verified int odd(int n)\n"
                                 "{\n"
                                 "    return even(n);\n"
                                 "}\n"
                                 "verified int above()\n"
                                 "{\n"
                                 "    return even(1);\n"
                                 "}\n",
                                 standard);
        const auto recursive = gate(*cycle, {"even", "odd", "above"});
        CPPL_CHECK(!recursive[0].has_value() && recursive[0].error().find("recursion") != std::string::npos);
        CPPL_CHECK(!recursive[1].has_value() && recursive[1].error().find("recursion") != std::string::npos);
        CPPL_CHECK(!recursive[2].has_value() &&
                   recursive[2].error().starts_with("it calls 'even', which is not covered: "));
    }
}

// A callee that can exit by an exception needs an exceptional edge at the
// call, which the lowering does not make yet, so its caller is refused by
// name; its twin, which terminates instead, is called and covered.
CPPL_TEST(a_call_of_a_callee_that_can_throw_is_refused) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int made(int a)\n"
                                   "{\n"
                                   "    int* p = new int(a);\n"
                                   "    delete p;\n"
                                   "    return a;\n"
                                   "}\n"
                                   "verified int quiet(int a) noexcept\n"
                                   "{\n"
                                   "    int* p = new int(a);\n"
                                   "    delete p;\n"
                                   "    return a;\n"
                                   "}\n"
                                   "verified int throwing(int a)\n"
                                   "{\n"
                                   "    return made(a);\n"
                                   "}\n"
                                   "verified int calm(int a)\n"
                                   "{\n"
                                   "    return quiet(a);\n"
                                   "}\n",
                                   standard);
        const auto judged = gate(*lowered, {"made", "quiet", "throwing", "calm"});
        CPPL_CHECK_EQ(judged.size(), std::size_t{4});
        CPPL_CHECK(judged[0].has_value());
        CPPL_CHECK(judged[1].has_value());
        CPPL_CHECK(!judged[2].has_value() &&
                   judged[2].error() == "it calls 'made', which can exit by an exception, and the resource program "
                                        "makes no exceptional edge at a call yet (SPEC.md MEM-058)");
        CPPL_CHECK(judged[3].has_value());
    }
}

namespace {

struct Refused {
    std::string_view function;
    std::string_view source;
    std::string_view rule;
    std::string_view names;
};

const std::vector<Refused>& refused_calls() {
    static const std::vector<Refused> forms{
        {"through_pointer",
         "int twice(int v)\n{\n    return v;\n}\nint (*chosen)(int) = twice;\n"
         "verified int through_pointer(int a)\n{\n    return chosen(a);\n}\n",
         "MEM-058", "a call through anything but the name of the function it calls"},
        {"through_reference",
         "int twice(int v)\n{\n    return v;\n}\nint (&named)(int) = twice;\n"
         "verified int through_reference(int a)\n{\n    return named(a);\n}\n",
         "MEM-058", "a call through anything but the name of the function it calls"},
        {"through_dereference",
         "int twice(int v)\n{\n    return v;\n}\n"
         "verified int through_dereference(int a)\n{\n    return (*twice)(a);\n}\n",
         "MEM-058", "a call through anything but the name of the function it calls"},
        {"static_member",
         "struct Holder {\n    static int get(int v)\n    {\n        return v;\n    }\n    int k;\n};\n"
         "Holder holder;\nverified int static_member(int a)\n{\n    return holder.get(a);\n}\n",
         "MEM-058", "a call through anything but the name of the function it calls"},
        {"virtual_member",
         "struct Base {\n    virtual int get()\n    {\n        return 1;\n    }\n};\nBase base;\n"
         "verified int virtual_member()\n{\n    return base.get();\n}\n",
         "MEM-065", "the virtual function 'get'"},
        {"operator_call",
         "enum class Tone { low, high };\nTone operator+(Tone l, Tone r)\n{\n    return l;\n}\n"
         "verified bool operator_call()\n{\n    Tone t = Tone::low + Tone::high;\n    return true;\n}\n",
         "MEM-058", "the overloaded operator 'operator+'"},
        {"builtin", "verified int builtin(int a)\n{\n    return __builtin_abs(a);\n}\n", "MEM-058",
         "the builtin '__builtin_abs'"},
        {"undefined", "int elsewhere(int v);\nverified int undefined(int a)\n{\n    return elsewhere(a);\n}\n",
         "MEM-058", "which this unit does not define"},
        {"variadic",
         "int count(int n, ...)\n{\n    return n;\n}\nverified int variadic(int a)\n{\n    return count(a);\n}\n",
         "MEM-058", "the variadic function 'count'"},
        {"specialized",
         "template <class T> T same(T v)\n{\n    return v;\n}\nverified int specialized(int a)\n{\n"
         "    return same(a);\n}\n",
         "MEM-058", "a specialization of a function template"},
        {"defaulted",
         "int scaled(int v, int by = 2)\n{\n    return v;\n}\nverified int defaulted(int a)\n{\n"
         "    return scaled(a);\n}\n",
         "MEM-058", "uses a default argument"},
        {"itself", "verified int itself(int a)\n{\n    return itself(a);\n}\n", "MEM-058", "recursion"},
        {"inside",
         "int twice(int v)\n{\n    return v;\n}\nverified int inside(int a)\n{\n    return twice(a) + 1;\n}\n",
         "MEM-058", "one inside another expression"},
        {"nested",
         "int twice(int v)\n{\n    return v;\n}\nverified int nested(int a)\n{\n    return twice(twice(a));\n}\n",
         "MEM-058", "one inside another expression"},
        {"tested",
         "int twice(int v)\n{\n    return v;\n}\nverified int tested(int a)\n{\n    if (twice(a) > 0)\n"
         "        return 1;\n    return 0;\n}\n",
         "MEM-058", "one inside another expression"},
        {"compound",
         "int twice(int v)\n{\n    return v;\n}\nverified int compound(int a)\n{\n    int x = 0;\n"
         "    x += twice(a);\n    return x;\n}\n",
         "MEM-058", "one inside another expression"},
        {"chained",
         "int twice(int v)\n{\n    return v;\n}\nverified int chained(int a)\n{\n    int x = 0;\n    int y = 0;\n"
         "    x = y = twice(a);\n    return x;\n}\n",
         "MEM-051", "inside an expression"},
    };
    return forms;
}

} // namespace

// Every call MEM-058 does not admit is refused where it stands, by name.
CPPL_TEST(every_other_call_is_refused_by_name) {
    for (const std::string_view standard : kStandards) {
        for (const Refused& form : refused_calls()) {
            const auto lowered = lower(form.source, standard);
            expect_refusal(*lowered, form.function, form.rule, form.names, standard, __LINE__);
        }
    }
}

// Outside the profile no body is lowered, calls included.
CPPL_TEST(outside_the_profile_no_call_is_lowered) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower(kChain, standard, false);
        for (const auto& function : lowered->unit.functions) {
            CPPL_CHECK(!function.resource_program.has_value());
            CPPL_CHECK(!function.resource_refusal.has_value());
        }
    }
}
