// What the resource lowering refuses (SPEC.md MEM-047, MEM-050, MEM-051,
// MEM-052): every statement, declaration, expression and implicit operation
// it does not model is refused where it stands, naming it and the rule, and
// none is stepped over. Each case is the nearest form outside what the
// lowering admits, and each runs in C++17, C++20, C++23 and C++26. A mutation that
// turns a refusal into a skip leaves one of these unrefused
// (scripts/test-mutations.sh).
//
// SPEC: EXPR-031, MEM-047, MEM-050, MEM-051, MEM-052

#include "cppl/clang/resource_program.hpp"
#include "cppl/testing/test.hpp"
#include "resource_program_test_support.hpp"

#include <string>
#include <string_view>
#include <vector>

using namespace cppl;
using namespace resource_program_test;

namespace {

struct Refused {
    std::string_view function;
    std::string_view source;
    std::string_view rule;
    std::string_view names; // part of the refusal's message
};

// Each unit declares what its function needs, then the function.
const std::vector<Refused>& refused_forms() {
    static const std::vector<Refused> forms{
        // Statements.
        {"chooses",
         "verified int chooses(int a)\n{\n    switch (a) {\n    case 1:\n        return 1;\n    default:\n"
         "        return 0;\n    }\n}\n",
         "MEM-052", "a SwitchStmt statement is not modeled"},
        {"jumps", "verified int jumps(int a)\n{\n    goto out;\nout:\n    return a;\n}\n", "MEM-052",
         "a GotoStmt statement is not modeled"},
        {"tries",
         "verified int tries(int a)\n{\n    try {\n        a = 1;\n    } catch (...) {\n    }\n    return a;\n}\n",
         "MEM-052", "a CXXTryStmt statement is not modeled"},
        {"ranges",
         "int table[2] = {1, 2};\nverified int ranges()\n{\n    for (int x : table) {\n        x = 0;\n    }\n"
         "    return 0;\n}\n",
         "MEM-052", "a CXXForRangeStmt statement is not modeled"},
        {"assembles", "verified void assembles()\n{\n    asm(\"nop\");\n}\n", "MEM-052", "statement is not modeled"},
        {"selects", "verified int selects(int a)\n{\n    if (int b = a; b > 0)\n        return 1;\n    return 0;\n}\n",
         "MEM-052", "an 'if' statement with an init-statement or a condition variable"},
        {"tests", "verified int tests(int a)\n{\n    if (int b = a)\n        return b;\n    return 0;\n}\n", "MEM-052",
         "an 'if' statement with an init-statement or a condition variable"},
        {"waits", "verified void waits(int a)\n{\n    while (int b = a)\n        a = b - 1;\n}\n", "MEM-052",
         "a 'while' loop with a condition variable"},
        {"counts", "verified void counts(int a)\n{\n    for (; int b = a;)\n        a = b - 1;\n}\n", "MEM-052",
         "a 'for' loop with a condition variable"},
        {"falls", "verified int falls(int a)\n{\n    if (a > 0)\n        return 1;\n}\n", "MEM-050",
         "control may reach the end of a function returning a value"},
        // Declarations.
        {"remembers", "verified int remembers(int a)\n{\n    static int calls = 0;\n    return a;\n}\n", "MEM-052",
         "local 'calls' is not an automatic object"},
        {"threads", "verified int threads(int a)\n{\n    thread_local int seen = 0;\n    return a;\n}\n", "MEM-052",
         "local 'seen' is not an automatic object"},
        {"points", "verified int points(int a)\n{\n    int* p;\n    return a;\n}\n", "MEM-055",
         "local pointer 'p' with no initializer"},
        {"wanders", "verified int wanders(int a)\n{\n    int* p = &a;\n    decltype(p) q;\n    return a;\n}\n",
         "MEM-055", "local pointer 'q' with no initializer"},
        {"refers", "verified int refers(int a)\n{\n    const int& r = a + 1;\n    return r;\n}\n", "MEM-055",
         "reference 'r' bound to anything but an object of its type"},
        {"lists", "verified int lists(int a)\n{\n    int values[2][2] = {};\n    return a;\n}\n", "MEM-057",
         "local 'values' is an array of more than one dimension"},
        {"floats", "verified int floats(int a)\n{\n    double d = 1.0;\n    return a;\n}\n", "MEM-052",
         "local 'd' is a value of type 'double'"},
        {"volatiles", "verified int volatiles(int a)\n{\n    volatile int v = 0;\n    return a;\n}\n", "MEM-052",
         "a volatile object"},
        {"records",
         "union Pair {\n    int first;\n    int second;\n};\nverified int records(int a)\n{\n    Pair p{};\n"
         "    return a;\n}\n",
         "MEM-066", "local 'p' is an object of class 'Pair', which has the form of a union"},
        {"ghosts", "verified int ghosts(int a)\n{\n    ghost int seen = a;\n    return a;\n}\n", "MEM-052",
         "a proof-only declaration in a body"},
        {"nests", "verified int nests(int a)\n{\n    struct Local {\n        int x;\n    };\n    return a;\n}\n",
         "MEM-052", "a StructDecl declared in a body is not modeled"},
        // Parameters, results and functions.
        {"aliases", "verified int aliases(int& a)\n{\n    return a;\n}\n", "MEM-069",
         "a function with a reference parameter is not modeled by the verified slice"},
        {"addresses", "verified int addresses(int* a)\n{\n    return 0;\n}\n", "MEM-052",
         "parameter 'a' is a value of type 'int *'"},
        {"halves", "verified double halves(int a)\n{\n    return 0.5;\n}\n", "MEM-052",
         "a function returning a value of type 'double'"},
        {"get", "struct Counter {\n    int value;\n    verified int get(int a)\n    {\n        return a;\n    }\n};\n",
         "MEM-052", "member"},
        {"shifted",
         "template <int N>\nverified int shifted(int a)\n{\n    return a + N;\n}\nint use()\n{\n"
         "    return shifted<1>(0);\n}\n",
         "MEM-052", "a specialization of a function template"},
        // Expressions.
        {"globals", "int counter = 1;\nverified int globals()\n{\n    return counter;\n}\n", "MEM-052",
         "'counter' is not an automatic object"},
        {"stores", "int counter = 1;\nverified void stores()\n{\n    counter = 2;\n}\n", "MEM-052",
         "'counter' is not an automatic object"},
        {"takes", "verified bool takes(int a)\n{\n    return &a != nullptr;\n}\n", "MEM-055",
         "the operator '!=' on a pointer is not modeled"},
        {"follows", "verified bool follows(int a)\n{\n    return &a - &a == 0;\n}\n", "MEM-057",
         "the operator '-' on a pointer"},
        {"calls", "int helper(int a);\nverified int calls(int a)\n{\n    return helper(a);\n}\n", "MEM-058",
         "which this unit does not define"},
        {"captures", "verified int captures(int a)\n{\n    return [] { return 1; }();\n}\n", "MEM-065",
         "a lambda's function call operator"},
        {"allocates", "verified void allocates(int a)\n{\n    delete new int(a);\n}\n", "MEM-056",
         "a 'new' other than the whole initializer of a local pointer"},
        {"sizes", "verified int sizes(int a)\n{\n    return sizeof(a);\n}\n", "MEM-052",
         "a UnaryExpr expression is not modeled"},
        {"classifies", "verified int classifies(int a)\n{\n    return __is_integral(decltype(a));\n}\n", "MEM-052",
         "'__is_integral(decltype(a))' at line 3 is not modeled"},
        {"locates", "verified int locates(int a)\n{\n    return __builtin_LINE() + a;\n}\n", "MEM-052",
         "'__builtin_LINE()' at line 3 is not modeled"},
        {"picks", "verified int picks(int a)\n{\n    return a > 0 ? 1 : 0;\n}\n", "MEM-052",
         "a ConditionalOperator expression is not modeled"},
        {"sequences", "verified int sequences(int a)\n{\n    return (a, 1);\n}\n", "MEM-052",
         "the operator ',' is not modeled"},
        {"masks", "verified int masks(int a)\n{\n    return a & 1;\n}\n", "MEM-052", "the operator '&' is not modeled"},
        {"doubles", "verified int doubles(int a)\n{\n    return a << 1;\n}\n", "MEM-052",
         "the operator '<<' is not modeled"},
        {"inverts", "verified int inverts(int a)\n{\n    return ~a;\n}\n", "MEM-052",
         "the operator '~' is not modeled"},
        {"discards", "verified void discards(int a)\n{\n    (void)a;\n}\n", "MEM-052",
         "a cast to a value of type 'void'"},
        {"throws", "verified int throws(int a)\n{\n    if (a > 0)\n        throw 1;\n    return a;\n}\n", "MEM-052",
         "a CXXThrowExpr expression is not modeled"},
        {"groups", "verified int groups(int a)\n{\n    return ({ a; });\n}\n", "MEM-052",
         "a StmtExpr expression is not modeled"},
        {"conjoins", "verified int conjoins(int a)\n{\n    bool both = a > 0 && a < 9;\n    return a;\n}\n", "MEM-052",
         "'&&' and '||' are modeled by the resource program only as a condition"},
        // Sequencing.
        {"chains", "verified int chains(int a)\n{\n    int b = 0;\n    b = a = 1;\n    return b;\n}\n", "MEM-051",
         "a full-expression may modify one object, at its top"},
        {"bumps", "verified int bumps(int a)\n{\n    int b = a++;\n    return b;\n}\n", "MEM-051",
         "a full-expression may modify one object, at its top"},
        {"accumulates", "verified int accumulates(int a)\n{\n    int b = (a += 1);\n    return b;\n}\n", "MEM-051",
         "a full-expression may modify one object, at its top"},
        {"steps", "verified int steps(int a)\n{\n    if (a++ > 0)\n        return 1;\n    return 0;\n}\n", "MEM-051",
         "a full-expression may modify one object, at its top"},
    };
    return forms;
}

} // namespace

// Each form outside the lowering is refused, under its rule, with its name.
CPPL_TEST(every_unmodeled_form_is_refused_by_name) {
    for (const std::string_view standard : kStandards) {
        for (const Refused& form : refused_forms()) {
            const auto lowered = lower(form.source, standard);
            const auto& function = function_named(*lowered, form.function);
            if (function.resource_program.has_value() || !function.resource_refusal.has_value()) {
                testing::fail(__FILE__, __LINE__,
                              "'" + std::string(form.function) + "' was not refused in " + std::string(standard));
            }
            const auto& refusal = *function.resource_refusal;
            if (refusal.rule != form.rule || refusal.message.find(form.names) == std::string::npos ||
                refusal.message.find("(SPEC.md " + std::string(form.rule) + ")") == std::string::npos ||
                refusal.location.line == 0) {
                testing::fail(__FILE__, __LINE__,
                              "'" + std::string(form.function) + "' in " + std::string(standard) +
                                  " was refused under " + refusal.rule + " as: " + refusal.message);
            }
        }
    }
}

// A refusal names where the form stands, not where the function does.
CPPL_TEST(a_refusal_stands_where_the_form_does) {
    for (const std::string_view standard : kStandards) {
        const auto lowered = lower("verified int later(int a)\n"
                                   "{\n"
                                   "    int b = a;\n"
                                   "    b = b + 1;\n"
                                   "    return b & 1;\n"
                                   "}\n",
                                   standard);
        const auto& refusal = refusal_of(*lowered, "later");
        CPPL_CHECK_EQ(refusal.location.line, 5U);
        CPPL_CHECK_EQ(refusal.location.file, std::string("main.cpp"));
    }
}
