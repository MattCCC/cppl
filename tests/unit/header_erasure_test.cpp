// Shared-header erasure (unit_header_erasure_test): what erasure keeps of a
// header and what it refuses, from readings written out by hand as Clang would
// preprocess the header in each language mode. tests/e2e/erased_headers.sh
// has Clang make the readings and native compilers consume the result.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/erasure/header.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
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
