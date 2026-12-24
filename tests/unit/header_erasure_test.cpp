// Shared-header erasure (unit_header_erasure_test): what erasure keeps of a
// header and what it refuses, from readings written out by hand as Clang would
// preprocess the header in each language mode. tests/e2e/erased_headers.sh
// has Clang make the readings and native compilers consume the result.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/erasure/header.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace {

using cppl::erasure::HeaderReading;

// The motivating header: one verified C-linkage declaration a C compiler, an
// Objective-C compiler and a C++ compiler each read.
const std::string kHalf = "#ifdef __cplusplus\n"
                          "extern \"C\" {\n"
                          "#endif\n"
                          "verified int half(int value) expects (value >= 0) ensures (result >= 0);\n"
                          "#ifdef __cplusplus\n"
                          "}\n"
                          "#endif\n";

// kHalf as C++ reads it, and as C reads it.
const std::string kHalfAsCpp = "# 1 \"half.h\"\n"
                               "\n"
                               "extern \"C\" {\n"
                               "\n"
                               "verified int half(int value) expects (value >= 0) ensures (result >= 0);\n"
                               "\n"
                               "}\n"
                               "\n";
const std::string kHalfAsC = "# 1 \"half.h\"\n"
                             "\n"
                             "\n"
                             "\n"
                             "verified int half(int value) expects (value >= 0) ensures (result >= 0);\n"
                             "\n"
                             "\n"
                             "\n";

// `text` with the first occurrence of each of `words` blanked.
std::string blanked(std::string text, const std::vector<std::string_view>& words) {
    for (const std::string_view word : words) {
        const std::size_t at = text.find(word);
        CPPL_CHECK(at != std::string::npos);
        text.replace(at, word.size(), std::string(word.size(), ' '));
    }
    return text;
}

const std::string kHalfErased = blanked(kHalf, {"verified", "expects (value >= 0) ensures (result >= 0)"});

std::optional<std::string> erased(const std::string& written, const std::vector<HeaderReading>& readings,
                                  cppl::diagnostics::Engine& engine) {
    return cppl::erasure::erase_header(written, "half.h", readings, engine);
}

bool mentions(const cppl::diagnostics::Engine& engine, std::string_view text) {
    for (const auto& diagnostic : engine.diagnostics()) {
        if (cppl::diagnostics::render(diagnostic).find(text) != std::string::npos) {
            return true;
        }
    }
    return false;
}

// Refused, saying `reason`, with no text.
void refused(const std::string& written, const std::vector<HeaderReading>& readings, std::string_view reason) {
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(!erased(written, readings, engine).has_value());
    CPPL_CHECK(engine.has_errors());
    CPPL_CHECK(mentions(engine, reason));
}

// The line of the loop that `written` is refused for, or 0 where it is erased.
std::uint32_t endless_at(const std::string& written) {
    const std::string read = "# 1 \"half.h\"\n" + written;
    cppl::diagnostics::Engine engine;
    if (erased(written, {HeaderReading{"C++", read}}, engine).has_value()) {
        return 0;
    }
    CPPL_CHECK_EQ(engine.diagnostics().size(), std::size_t{1});
    CPPL_CHECK(mentions(engine, "itself, and its compiler lets it return there where this loop does not end"));
    return engine.diagnostics().front().location.line;
}

// A verified function defined with the statements `body`, which begin line 2.
std::string verified_with(const std::string& body) {
    return "verified inline unsigned f(unsigned n) ensures (result == 1u) {\n" + body + "return 1u;}\n";
}

} // namespace

// SPEC: TU-005, TU-006
CPPL_TEST(the_motivating_header_keeps_its_declaration_linkage_and_directives) {
    cppl::diagnostics::Engine engine;
    const std::optional<std::string> result =
        erased(kHalf, {HeaderReading{"C++", kHalfAsCpp}, HeaderReading{"C", kHalfAsC}}, engine);
    CPPL_CHECK(result.has_value());
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(*result, kHalfErased);
    CPPL_CHECK(result->find("int half(int value)") != std::string::npos);
    CPPL_CHECK(result->find("extern \"C\" {") != std::string::npos);
    CPPL_CHECK(cppl::erasure::erased_by_deletion(kHalf, *result, "half.h", engine));
}

// SPEC: TU-005, TU-010
CPPL_TEST(a_header_with_no_cpp_l_construct_is_its_own_erased_form) {
    const std::string written = "#ifndef ORDINARY_H\n"
                                "#define ORDINARY_H\n"
                                "struct options { int verified; int expects; };\n"
                                "int law(int proof);\n"
                                "#endif\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "\n"
                             "\n"
                             "struct options { int verified; int expects; };\n"
                             "int law(int proof);\n"
                             "\n";
    cppl::diagnostics::Engine engine;
    const std::optional<std::string> result =
        erased(written, {HeaderReading{"C++", read}, HeaderReading{"C", read}}, engine);
    CPPL_CHECK(result.has_value());
    CPPL_CHECK_EQ(*result, written);
}

// SPEC: TU-010
CPPL_TEST(erasing_a_header_twice_writes_the_same_bytes) {
    cppl::diagnostics::Engine first_engine;
    cppl::diagnostics::Engine second_engine;
    const std::vector<HeaderReading> readings = {HeaderReading{"C++", kHalfAsCpp}, HeaderReading{"C", kHalfAsC}};
    CPPL_CHECK(erased(kHalf, readings, first_engine) == erased(kHalf, readings, second_engine));
}

// A construct the header spells through a macro is erased only by changing
// the macro, which erasure never does.
// SPEC: TU-006
CPPL_TEST(a_construct_a_macro_spells_is_refused) {
    const std::string written = "#define REQUIRES(c) expects (c)\n"
                                "verified int half(int value) REQUIRES(value >= 0);\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "\n"
                             "verified int half(int value) expects (value >= 0);\n";
    refused(written, {HeaderReading{"C++", read}}, "spelled by a macro's expansion");
}

// SPEC: TU-005, TU-006, WORD-009. The ends of a contract match even
// when a command-line definition supplies a clause in the middle.
CPPL_TEST(a_macro_cannot_supply_an_inner_construct) {
    const std::string written = "verified int f(int n) expects (n > 0) POST (result > 0);\n";
    const std::string read = "# 1 \"half.h\"\nverified int f(int n) expects (n > 0) ensures (result > 0);\n";
    refused(written, {HeaderReading{"C++", read}}, "macro's expansion at 'ensures'");
    const std::string law = "law same(DOMAIN n) proves (n == n);\n";
    const std::string domain = "# 1 \"half.h\"\nlaw same(@N n) proves (n == n);\n";
    refused(law, {HeaderReading{"C++", domain}}, "macro's expansion at '@'");
}

// SPEC: TU-005, TU-006, TU-010. Ordinary values supplied by the
// configuration stay usable. The declaration keeps its storage class.
CPPL_TEST(a_configuration_value_can_appear_in_a_written_clause) {
    const std::string written = "static verified int f(int n) expects (n < LIMIT) ensures (result < n);\n";
    const std::string read = "# 1 \"half.h\"\nstatic verified int f(int n) expects (n < 10) ensures (result < n);\n";
    cppl::diagnostics::Engine engine;
    const auto result = erased(written, {HeaderReading{"C++", read}}, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(result == blanked(written, {"verified", "expects (n < LIMIT) ensures (result < n)"}));
}

// SPEC: TU-006, TU-008. Digraphs, comments and line splicing are resolved
// before deciding whether a replacement list contains a construct word.
CPPL_TEST(header_directives_are_checked_as_logical_lines) {
    const std::string read = "# 1 \"half.h\"\n\n\nint f();\n";
    for (const auto* directive : {"%:define BODY ensures", "#/**/define/**/BODY ensures", "#def\\\nine BODY ensures",
                                  "#define BODY ens\\\r\nures", "#define BODY ens\\ \t\nures"}) {
        refused(std::string(directive) + "\nint f();\n", {HeaderReading{"C++", read}},
                "the macro 'BODY' expands to 'ensures'");
    }
    for (const auto* word : {"type", "trusted", "verified", "ghost", "proof", "law", "@Seq"}) {
        refused(std::string("#define BODY ") + word + "\nint f();\n", {HeaderReading{"C++", read}},
                "the macro 'BODY' expands to");
    }
    refused("#line NEXT\nint f();\n", {HeaderReading{"C++", read}}, "past a line directive");
    refused("%:/**/line 3\nint f();\n", {HeaderReading{"C++", read}}, "past a line directive");

    const std::string ordinary = "%:define WORD \"verified\" /* proof */\n#define ID(x) (x)\nint f();\n";
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(erased(ordinary, {HeaderReading{"C++", read}}, engine) == ordinary);
    CPPL_CHECK(!engine.has_errors());
}

// The same, the macro continued by a backslash onto a line of its own: it is
// still the macro's expansion that spells the clause.
// SPEC: TU-006
CPPL_TEST(a_construct_a_continued_macro_spells_is_refused) {
    const std::string written = "#define REQUIRES(c) \\\n"
                                "    expects (c)\n"
                                "verified int half(int value) REQUIRES(value >= 0);\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "\n"
                             "\n"
                             "verified int half(int value) expects (value >= 0);\n";
    refused(written, {HeaderReading{"C++", read}}, "spelled by a macro's expansion");
}

// SPEC: TU-008
CPPL_TEST(a_construct_on_a_line_no_mode_reads_is_refused) {
    const std::string written = "#ifdef UNREAD\n"
                                "verified int half(int value) expects (value >= 0);\n"
                                "#endif\n"
                                "int other(int value);\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "\n"
                             "\n"
                             "\n"
                             "int other(int value);\n";
    refused(written, {HeaderReading{"C++", read}, HeaderReading{"C", read}},
            "no language mode reads it in this configuration");
}

// SPEC: TU-008
CPPL_TEST(a_macro_that_expands_to_cpp_l_is_refused) {
    const std::string written = "#define CONTRACT(c) \\\n"
                                "    ensures (c)\n"
                                "int other(int value);\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "\n"
                             "\n"
                             "int other(int value);\n";
    refused(written, {HeaderReading{"C++", read}}, "the macro 'CONTRACT' expands to 'ensures'");
}

// In Objective-C++, `@end` ends the container before it, so a contract right
// after it is recognized and erased as in C++ (RFC 0032 CLI-007).
// SPEC: TU-006
CPPL_TEST(a_construct_after_an_objective_c_container_is_erased) {
    const std::string written = "@interface HLFHalver\n"
                                "@end\n"
                                "verified int twice(int value) expects (value < 1000);\n";
    const std::string read = "# 1 \"half.h\"\n" + written;
    cppl::diagnostics::Engine engine;
    const std::optional<std::string> result =
        erased(written, {HeaderReading{"Objective-C++", read, cppl::frontend::Dialect::ObjectiveCpp}}, engine);
    CPPL_CHECK(result.has_value());
    CPPL_CHECK(!engine.has_errors());
    if (result.has_value()) {
        CPPL_CHECK_EQ(*result, blanked(written, {"verified", "expects (value < 1000)"}));
    }
}

// SPEC: TU-009
CPPL_TEST(a_refinement_type_is_refused) {
    const std::string written = "type Small = unsigned where (self < 10u);\n";
    const std::string read = "# 1 \"half.h\"\n" + written;
    refused(written, {HeaderReading{"C++", read}}, "the refinement type 'Small' cannot be erased");
}

// A validation is runtime code (ERASE-012): erasing it as proof would delete the
// test the program runs.
// SPEC: TU-009
CPPL_TEST(a_validation_is_refused) {
    const std::string written = "type Percentage = int where (self >= 0 && self <= 100);\n"
                                "verified inline int clamped(int raw) ensures (result >= 0) {\n"
                                "    if (validate<Percentage>(raw)) {\n"
                                "        return raw;\n"
                                "    }\n"
                                "    return 0;\n"
                                "}\n";
    const std::string read = "# 1 \"half.h\"\n" + written;
    refused(written, {HeaderReading{"C++", read}}, "a validation cannot be erased from a shared header");
}

// SPEC: TU-009
CPPL_TEST(a_case_split_is_refused) {
    const std::string written = "enum class Mode { idle, busy };\n"
                                "verified inline unsigned settled(Mode m)\n"
                                "    expects (static_cast<unsigned>(m) <= 1u)\n"
                                "{\n"
                                "    cases m {\n"
                                "        Mode::idle => {\n"
                                "        }\n"
                                "        Mode::busy => {\n"
                                "        }\n"
                                "    }\n"
                                "    return static_cast<unsigned>(m);\n"
                                "}\n";
    const std::string read = "# 1 \"half.h\"\n" + written;
    refused(written, {HeaderReading{"C++", read}}, "a case split cannot be erased from a shared header");
}

// SPEC: TU-009
CPPL_TEST(clauses_on_a_function_that_is_not_verified_are_refused) {
    const std::string written = "inline int half(int value) expects (value >= 0);\n";
    const std::string read = "# 1 \"half.h\"\n" + written;
    refused(written, {HeaderReading{"C++", read}}, "which is not 'verified'");
}

// Whoever includes an erased header compiles the definitions it holds, and a
// compiler takes their loops to end. One that is not shown to end is refused,
// in whatever form it is written and wherever in the body it stands.
// SPEC: CORRECT-007
CPPL_TEST(a_definition_with_a_loop_not_shown_to_end_is_refused) {
    const std::string turning = "while (n != 0u) { n = n + 2u; }\n";
    for (const std::string& body :
         {turning, std::string("while (n != 0u) invariant (n >= 0u) { n = n + 2u; }\n"),
          std::string("for (; n != 0u;) { n = n + 2u; }\n"),
          std::string("for (; n != 0u; n = n != 3u ? n + 2u : 3u) {}\n"), std::string("for (id n in list) {}\n"),
          std::string("do { n = n + 2u; } while (n != 0u);\n"), "[&] { " + turning + " }();\n"}) {
        CPPL_CHECK_EQ(endless_at(verified_with(body)), 2u);
    }
    // Beside loops that nothing is refused for, and within one of them.
    for (const std::string& body : {"while (n != 0u) decreases (n) { n = n - 1u;\n" + turning + "}\n",
                                    "for (unsigned each : list) {\n" + turning + "}\n",
                                    "do decreases (n) { n = n - 1u; } while (n != 0u);\n" + turning,
                                    "unsafe { while (n != 0u) {} }\n" + turning}) {
        CPPL_CHECK_EQ(endless_at(verified_with(body)), 3u);
    }
}

// SPEC: CORRECT-007
CPPL_TEST(a_definition_whose_loops_are_shown_to_end_is_erased) {
    for (const std::string body :
         {"while (n != 0u) decreases (n) { n = n - 1u; }\n", "do decreases (n) { n = n - 1u; } while (n != 0u);\n",
          "do invariant (n > 0u) decreases (n) { n = n - 1u; } while (n != 0u);\n",
          "for (unsigned each : list) { n = each; }\n", "for (unsigned at = 0u; unsigned each : list) { n = each; }\n",
          "for (unsigned each : [&] { n = 0u; return list; }()) { n = each; }\n",
          "unsafe { while (n != 0u) { n = n + 2u; } }\n", "n = 0u;\n"}) {
        CPPL_CHECK_EQ(endless_at(verified_with(body)), 0u);
    }
}

// The definition is refused wherever the header writes it: marked itself, or
// apart from the declaration that states the contract, where only its name
// tells whose it is.
// SPEC: CORRECT-007
CPPL_TEST(a_definition_apart_from_its_contract_is_refused_for_its_loop) {
    const std::string turning = " {\n    while (n != 0u) { n = n + 2u; }\n    return 1u;\n}\n";
    const std::string contract = " ensures (result == 1u)";
    const std::string member = "struct C { verified unsigned f(unsigned n)" + contract + "; };";
    const std::vector<std::string> headers = {
        "\ntemplate <typename T> verified unsigned f(T n)" + contract + turning,
        "\nstruct C { verified unsigned f(unsigned n)" + contract + turning + "};\n",
        "verified unsigned f(unsigned n)" + contract + ";\ninline unsigned f(unsigned n)" + turning,
        "extern \"C\" { verified unsigned f(unsigned n)" + contract + ";\ninline unsigned f(unsigned n)" + turning +
            "}\n",
        "namespace m { verified unsigned f(unsigned n)" + contract + "; }\ninline unsigned m::f(unsigned n)" + turning,
        member + "\ninline unsigned C::f(unsigned n)" + turning,
        "template <class T> struct C { verified unsigned f(T n)" + contract +
            "; };\ntemplate <class T> unsigned C<T>::f(T n)" + turning,
        "struct C { verified C(unsigned n) ensures (a == n); unsigned a; };\ninline C::C(unsigned n) : a{n}" + turning,
        "struct C { verified C(int n) ensures (a == n); int a, b; };\ninline C::C(int n) : a{n}, b{n}" + turning,
        "template <class T> verified unsigned f(T n)" + contract +
            ";\ntemplate <class T> unsigned f(T n) requires requires { n + n; } && requires { n - n; }" + turning,
        "template <class T> verified unsigned f(T n)" + contract +
            ";\ntemplate <class T> unsigned f(T n) requires requires { n + n; } || requires { n - n; }" + turning,
        "struct C { verified ~C() ensures (a == 0u); unsigned a; };\ninline C::~C()" + turning,
        "struct C { verified bool operator==(C n) const ensures (result); };\ninline bool C::operator==(C n) const" +
            turning,
        "verified unsigned f(unsigned n)" + contract + ";\ninline unsigned f(unsigned n) try" + turning +
            "catch (...) { return 1u; }\n",
        "verified unsigned f(unsigned n)" + contract + ";\nauto (*f(unsigned n))(int) -> int" + turning};
    for (const std::string& written : headers) {
        CPPL_CHECK_EQ(endless_at(written), 3u);
    }
    // The handler of a function-try-block belongs to the definition.
    CPPL_CHECK_EQ(endless_at("verified unsigned f(unsigned n)" + contract +
                             ";\ninline unsigned f(unsigned n) try { return 1u; } catch (...)" + turning),
                  3u);
    // A class may be called by another name than its own.
    const std::string renamed = "\ninline unsigned D::f(unsigned n)" + turning;
    const std::vector<std::string> classes = {member + "using D = C;" + renamed, member + "typedef C D;" + renamed,
                                              member + "typedef C B, D;" + renamed,
                                              member + "namespace m { struct D {}; } using D = C;" + renamed,
                                              member + "namespace m { struct D {}; } typedef C D;" + renamed};
    for (const std::string& written : classes) {
        CPPL_CHECK_EQ(endless_at(written), 3u);
    }
    CPPL_CHECK_EQ(endless_at("namespace m { struct D {}; } typedef struct C { verified unsigned f(unsigned n)" +
                             contract + "; } D;\ninline unsigned D::f(unsigned n)" + turning),
                  3u);
    // And a namespace by the name of a class.
    CPPL_CHECK_EQ(endless_at("namespace k { struct m {}; } namespace m { verified unsigned f(unsigned n)" + contract +
                             "; }\ninline unsigned m::f(unsigned n)" + turning),
                  3u);
}

// Its loops are not looked at where a function has no contract, or where the
// class shows that it is not the verified one of its name.
// SPEC: CORRECT-007
CPPL_TEST(a_loop_of_a_function_that_is_not_verified_is_kept) {
    const std::string turning = " {\n    while (n != 0u) { n = n + 2u; }\n    return 1u;\n}\n";
    const std::string contract = " ensures (result == 1u);\n";
    const std::string other = " { unsigned f(unsigned n); };\ninline unsigned B::f(unsigned n)" + turning;
    const std::vector<std::string> headers = {
        "verified unsigned f(unsigned n)" + contract + "inline unsigned g(unsigned n)" + turning,
        "verified unsigned f(unsigned n)" + contract + "const unsigned one = f(1u);\ninline unsigned g(unsigned n)" +
            turning,
        "verified unsigned f(unsigned n)" + contract + "inline unsigned g(unsigned n) { if (f(n) == 1u)" + turning +
            "return 0u; }\n",
        "verified unsigned fold(unsigned n)" + contract + "inline unsigned f(unsigned n)" + turning,
        "verified unsigned f(unsigned n)" + contract + "struct B" + other,
        "struct C { verified unsigned f(unsigned n)" + contract + "};\nstruct B" + other,
        "struct C { verified unsigned f(unsigned n)" + contract + "};\nclass [[nodiscard]] alignas(8) B" + other,
        "struct C { verified unsigned f(unsigned n)" + contract + "};\ninline unsigned f(unsigned n)" + turning,
        "struct C { verified ~C() ensures (a == 0u); unsigned a; C(unsigned n); };\ninline C::C(unsigned n)" + turning};
    for (const std::string& written : headers) {
        CPPL_CHECK_EQ(endless_at(written), 0u);
    }
}

// The header is refused where it states the contract or writes the definition,
// though another file writes the other. A header that only includes both is
// not: each file it includes is erased, or left as it is, on its own.
// SPEC: CORRECT-007, TU-006
CPPL_TEST(a_loop_is_refused_in_the_header_that_states_the_contract_or_defines_the_function) {
    const std::string contract = " unsigned f(unsigned n) ensures (result == 1u)";
    const std::string body = " { while (n != 0u) { n = n + 2u; } return 1u; }\n";
    const std::string defined = "inline unsigned f(unsigned n)" + body;
    // What half.h writes on its first line, what the header has that its second
    // line includes, and what half.h writes after that.
    const auto written = [](const std::string& first, const std::string& last) {
        return first + "\n#include \"inner.h\"\n" + last;
    };
    const auto read = [](const std::string& first, const std::string& inner, const std::string& last) {
        return "# 1 \"half.h\"\n" + first + "\n# 1 \"inner.h\" 1\n" + inner + "# 3 \"half.h\" 2\n" + last;
    };
    const std::string reason = "every unit that includes the erased header compiles 'f' itself";
    const std::string defined_here = read("", "verified" + contract + ";\n", defined);
    refused(written("", defined), {HeaderReading{"C++", defined_here}}, reason);
    const std::string declared_here = read("verified" + contract + ";", defined, "");
    refused(written("verified" + contract + ";", ""), {HeaderReading{"C++", declared_here}}, reason);
    const std::string looping_here = read("", "verified inline" + contract + "\n", body);
    refused(written("", body), {HeaderReading{"C++", looping_here}}, reason);
    // The function is named here, and its contract and its body are each
    // another header's.
    const std::string named = "inline unsigned f(unsigned n)\n";
    const std::string named_here =
        read("", "verified" + contract + ";\n", named + "# 1 \"body.h\" 1\n" + body + "# 5 \"half.h\" 2\n");
    refused(written("", named + "#include \"body.h\"\n"), {HeaderReading{"C++", named_here}}, reason);

    const std::string nothing_here = read("", "verified" + contract + ";\n" + defined, "");
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(erased(written("", ""), {HeaderReading{"C++", nothing_here}}, engine).has_value());
    CPPL_CHECK(mentions(engine, "'inner.h', which 'half.h' includes, writes C++L"));
}

// SPEC: TU-006
CPPL_TEST(a_construct_around_a_line_its_reading_skips_is_refused) {
    const std::string written = "verified int half(int value)\n"
                                "    expects (value >= 0\n"
                                "#ifdef NARROW\n"
                                "             && value < 10\n"
                                "#endif\n"
                                "    );\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "verified int half(int value)\n"
                             "    expects (value >= 0\n"
                             "\n"
                             "\n"
                             "\n"
                             "    );\n";
    refused(written, {HeaderReading{"C++", read}}, "encloses line 4, which C++ does not read");
}

// A directive between a declaration's clauses stays byte for byte, and the
// clauses around it go.
// SPEC: TU-006, ERASE-017
CPPL_TEST(a_directive_inside_a_construct_is_kept) {
    const std::string written = "verified int half(int value)\n"
                                "    expects (value >= 0)\n"
                                "#if 1\n"
                                "    ensures (result >= 0)\n"
                                "#endif\n"
                                "    ;\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "verified int half(int value)\n"
                             "    expects (value >= 0)\n"
                             "\n"
                             "    ensures (result >= 0)\n"
                             "\n"
                             "    ;\n";
    cppl::diagnostics::Engine engine;
    const std::optional<std::string> result = erased(written, {HeaderReading{"C++", read}}, engine);
    CPPL_CHECK(result.has_value());
    CPPL_CHECK_EQ(*result, blanked(written, {"verified", "expects (value >= 0)", "ensures (result >= 0)"}));
}

// SPEC: TU-006
CPPL_TEST(a_construct_written_partly_in_another_file_is_refused) {
    const std::string written = "verified int half(int value)\n"
                                "#include \"clauses.h\"\n"
                                "    ;\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "verified int half(int value)\n"
                             "# 1 \"clauses.h\" 1\n"
                             "    expects (value >= 0)\n"
                             "# 3 \"half.h\" 2\n"
                             "    ;\n";
    refused(written, {HeaderReading{"C++", read}}, "written partly in another file");
}

// A Law is one proof-only span: the part another file writes is not the
// header's to delete, and the part the header writes is not the whole Law.
// SPEC: TU-006
CPPL_TEST(a_law_written_partly_in_another_file_is_refused) {
    const std::string written = "law shrinks(unsigned value)\n"
                                "#include \"proves.h\"\n"
                                "    ;\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "law shrinks(unsigned value)\n"
                             "# 1 \"proves.h\" 1\n"
                             "    proves (value / 2u <= value)\n"
                             "# 3 \"half.h\" 2\n"
                             "    ;\n";
    refused(written, {HeaderReading{"C++", read}}, "this C++L construct is written partly in another file");
}

// SPEC: TU-006
CPPL_TEST(a_line_directive_in_the_header_is_refused) {
    const std::string written = "#line 40\n"
                                "verified int half(int value) expects (value >= 0);\n";
    const std::string read = "# 1 \"half.h\"\n"
                             "\n"
                             "# 40 \"half.h\"\n"
                             "verified int half(int value) expects (value >= 0);\n";
    refused(written, {HeaderReading{"C++", read}}, "past a line directive");
}

// SPEC: TU-006, TU-008
CPPL_TEST(a_reading_with_malformed_cpp_l_is_refused) {
    const std::string written = "verified int half(int value) expects ();\n";
    const std::string read = "# 1 \"half.h\"\n" + written;
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(!erased(written, {HeaderReading{"C++", read}}, engine).has_value());
    CPPL_CHECK(engine.has_errors());
    CPPL_CHECK(mentions(engine, "in the header as C++ reads it"));
}

// Erasure replaces bytes by spaces and nothing else; each newline and every
// directive line stays where it is.
// SPEC: TU-006
CPPL_TEST(an_erasure_that_changes_more_than_cpp_l_is_refused) {
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(cppl::erasure::erased_by_deletion(kHalf, kHalfErased, "half.h", engine));
    CPPL_CHECK(!engine.has_errors());

    // A directive blanked with the construct around it.
    const std::string directive_lost = blanked(kHalfErased, {"#endif"});
    CPPL_CHECK(!cppl::erasure::erased_by_deletion(kHalf, directive_lost, "half.h", engine));
    CPPL_CHECK(engine.has_errors());

    const std::string continued = "%:define LIMIT \\"
                                  " \t\r\n100\nint f();\n";
    cppl::diagnostics::Engine continued_engine;
    CPPL_CHECK(!cppl::erasure::erased_by_deletion(continued, blanked(continued, {"100"}), "half.h", continued_engine));
    CPPL_CHECK(continued_engine.has_errors());

    // A byte altered rather than blanked.
    std::string altered = kHalfErased;
    altered[altered.find("int value")] = 'I';
    cppl::diagnostics::Engine altered_engine;
    CPPL_CHECK(!cppl::erasure::erased_by_deletion(kHalf, altered, "half.h", altered_engine));

    // A newline blanked, which would move every line below it.
    std::string joined = kHalfErased;
    joined[joined.find('\n')] = ' ';
    cppl::diagnostics::Engine joined_engine;
    CPPL_CHECK(!cppl::erasure::erased_by_deletion(kHalf, joined, "half.h", joined_engine));

    // A byte added.
    cppl::diagnostics::Engine longer_engine;
    CPPL_CHECK(!cppl::erasure::erased_by_deletion(kHalf, kHalfErased + " ", "half.h", longer_engine));
}

// SPEC: TU-006, TU-007
CPPL_TEST(the_erased_header_reads_as_the_header_with_its_cpp_l_erased) {
    const std::string erased_as_cpp = "# 1 \"half.h\"\n"
                                      "\n"
                                      "extern \"C\" {\n"
                                      "\n"
                                      "int half(int value) ;\n"
                                      "\n"
                                      "}\n"
                                      "\n";
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", kHalfAsCpp}, erased_as_cpp, engine));
    CPPL_CHECK(!engine.has_errors());
}

// SPEC: TU-006
CPPL_TEST(an_erased_header_that_changes_a_declaration_is_refused) {
    const std::string changed = "# 1 \"half.h\"\n"
                                "\n"
                                "extern \"C\" {\n"
                                "\n"
                                "int half(long value) ;\n"
                                "\n"
                                "}\n"
                                "\n";
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(!cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", kHalfAsCpp}, changed, engine));
    CPPL_CHECK(mentions(engine, "does not read as the header does with its C++L erased"));

    // A linkage lost is a change too.
    const std::string unlinked = "# 1 \"half.h\"\n"
                                 "\n"
                                 "\n"
                                 "\n"
                                 "int half(int value) ;\n"
                                 "\n"
                                 "\n"
                                 "\n";
    cppl::diagnostics::Engine unlinked_engine;
    CPPL_CHECK(
        !cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", kHalfAsCpp}, unlinked, unlinked_engine));

    // So is a declaration moved to another line.
    const std::string moved = "# 1 \"half.h\"\n"
                              "\n"
                              "extern \"C\" {\n"
                              "int half(int value) ;\n"
                              "\n"
                              "\n"
                              "}\n"
                              "\n";
    cppl::diagnostics::Engine moved_engine;
    CPPL_CHECK(!cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", kHalfAsCpp}, moved, moved_engine));
}

// SPEC: TU-006
CPPL_TEST(an_erased_header_that_loses_a_directive_is_refused) {
    const std::string packed = "# 1 \"half.h\"\n"
                               "#pragma pack(push, 1)\n"
                               "struct record { char tag; int value; };\n"
                               "#pragma pack(pop)\n";
    const std::string unpacked = "# 1 \"half.h\"\n"
                                 "\n"
                                 "struct record { char tag; int value; };\n"
                                 "#pragma pack(pop)\n";
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(!cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", packed}, unpacked, engine));
    CPPL_CHECK(mentions(engine, "here C++ reads 'struct' in the erased header, and '#pragma pack(push, 1)'"));
}

// SPEC: TU-007
CPPL_TEST(an_erased_header_that_keeps_a_cpp_l_construct_is_refused) {
    const std::string kept = "# 1 \"half.h\"\n"
                             "\n"
                             "extern \"C\" {\n"
                             "\n"
                             "int half(int value) expects (value >= 0) ;\n"
                             "\n"
                             "}\n"
                             "\n";
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(!cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", kHalfAsCpp}, kept, engine));
    CPPL_CHECK(mentions(engine, "a C++L construct is left in the erased header as C++ reads it"));

    const std::string specifier = "# 1 \"half.h\"\n"
                                  "\n"
                                  "extern \"C\" {\n"
                                  "\n"
                                  "verified int half(int value) ;\n"
                                  "\n"
                                  "}\n"
                                  "\n";
    cppl::diagnostics::Engine specifier_engine;
    CPPL_CHECK(
        !cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", kHalfAsCpp}, specifier, specifier_engine));
    CPPL_CHECK(mentions(specifier_engine, "a C++L construct is left in the erased header"));

    const std::string domain = "# 1 \"half.h\"\n"
                               "\n"
                               "extern \"C\" {\n"
                               "\n"
                               "int half(int value) ; int @N;\n"
                               "\n"
                               "}\n"
                               "\n";
    cppl::diagnostics::Engine domain_engine;
    CPPL_CHECK(!cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", kHalfAsCpp}, domain, domain_engine));
    CPPL_CHECK(mentions(domain_engine, "a mathematical domain is left in the erased header as C++ reads it"));
}

// An erased header CPPL cannot read where it reads the header is not ordinary
// source.
// SPEC: TU-007
CPPL_TEST(an_erased_header_with_malformed_cpp_l_is_refused) {
    const std::string malformed = "# 1 \"half.h\"\n"
                                  "\n"
                                  "extern \"C\" {\n"
                                  "\n"
                                  "int half(int value) expects ();\n"
                                  "\n"
                                  "}\n"
                                  "\n";
    cppl::diagnostics::Engine engine;
    CPPL_CHECK(!cppl::erasure::check_erased_reading("half.h", HeaderReading{"C++", kHalfAsCpp}, malformed, engine));
    CPPL_CHECK(mentions(engine, "the erased header does not read as ordinary C++"));
}
