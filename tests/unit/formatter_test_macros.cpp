// Formatter tests (formatter_test): declarations a macro leads, as
// `EXPORT_API verified int f(...)`. The formatter reads source before the
// preprocessor expands the macro, so it lays such a declaration out as C++L
// where the file shows the macro is what CPPL reads past, and otherwise leaves
// it exactly as written. formatter_test.cpp lists the canonical rules under
// test.

#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <cstddef>
#include <string>

using namespace formatter_test_detail;

using namespace cppl;

namespace {

const std::string kExport = "#define EXPORT_API __attribute__((visibility(\"default\")))\n\n";

} // namespace

// -----------------------------------------------------------------------------
// Laid out as C++L
// -----------------------------------------------------------------------------

CPPL_TEST(macro_before_verified_lays_its_clauses_out_as_cppl) {
    const std::string input =
        kExport + "EXPORT_API verified int f(int v) expects (v >= 0) ensures (result >= 0) { return v; }\n";
    const std::string canonical = kExport + "EXPORT_API verified int f(int v)\n"
                                            "    expects (v >= 0)\n"
                                            "    ensures (result >= 0)\n"
                                            "{\n"
                                            "    return v;\n"
                                            "}\n";
    CPPL_CHECK_EQ(format_text(input), canonical);
    CPPL_CHECK_EQ(format_text(canonical), canonical);
}

// Each macro is read through its definitions: one per branch of a
// conditional, one naming another, one empty, and one continued on a second
// line.
CPPL_TEST(several_macros_before_verified_are_each_read_through_their_definitions) {
    const std::string definitions = "#ifdef _WIN32\n"
                                    "#define EXPORT_API __declspec(dllexport)\n"
                                    "#else\n"
                                    "#define EXPORT_API __attribute__((visibility(\"default\")))\n"
                                    "#endif\n"
                                    "#define INLINE_API inline\n"
                                    "#define BOTH_API EXPORT_API INLINE_API\n"
                                    "#define NOTHING_API\n"
                                    "#define HIDDEN_API \\\n"
                                    "    [[gnu::visibility(\"hidden\")]]\n"
                                    "\n";
    const std::string input = definitions + "BOTH_API NOTHING_API HIDDEN_API verified int f(int v) expects(v>=0) "
                                            "ensures(result>=0) { return v; }\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("BOTH_API NOTHING_API HIDDEN_API verified int f(int v)\n"
                              "    expects (v >= 0)\n"
                              "    ensures (result >= 0)\n"
                              "{\n"
                              "    return v;\n"
                              "}\n") != std::string::npos);
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

// An ordinary specifier on either side of the macro is C++'s own word, read as
// C++ reads it rather than taken for a macro.
CPPL_TEST(specifiers_around_a_macro_are_read_as_cpp_reads_them) {
    const std::string input = kExport + "static EXPORT_API inline verified int f(int v) expects(v>=0) { return v; }\n";
    CPPL_CHECK_EQ(format_text(input), kExport + "static EXPORT_API inline verified int f(int v)\n"
                                                "    expects (v >= 0)\n"
                                                "{\n"
                                                "    return v;\n"
                                                "}\n");
}

CPPL_TEST(macro_before_pure_lays_out_as_without_it) {
    const std::string input = kExport + "EXPORT_API pure int h(int v) expects(v>=0) { return v; }\n"
                                        "EXPORT_API verified pure int k(int v) ensures(result==v) { return v; }\n";
    CPPL_CHECK_EQ(format_text(input), kExport + "EXPORT_API pure int h(int v)\n"
                                                "    expects (v >= 0)\n"
                                                "{\n"
                                                "    return v;\n"
                                                "}\n"
                                                "EXPORT_API verified pure int k(int v)\n"
                                                "    ensures (result == v)\n"
                                                "{\n"
                                                "    return v;\n"
                                                "}\n");
}

// An unsafe function states no contract, so its layout is that of C++: the
// macro changes nothing about it.
CPPL_TEST(macro_before_unsafe_lays_out_as_without_it) {
    const std::string input = kExport + "EXPORT_API unsafe int u(int v) { return v; }\n"
                                        "unsafe int w(int v) { return v; }\n";
    CPPL_CHECK_EQ(format_text(input), kExport + "EXPORT_API unsafe int u(int v) {\n"
                                                "    return v;\n"
                                                "}\n"
                                                "unsafe int w(int v) {\n"
                                                "    return v;\n"
                                                "}\n");
}

CPPL_TEST(linkage_and_a_macro_before_verified_lay_out_as_cppl) {
    const std::string input = kExport + "extern \"C\" EXPORT_API verified int g(int v) expects (v >= 0) { return v; }\n"
                                        "extern \"C\" {\n"
                                        "EXPORT_API verified int c(int v) expects (v >= 0) { return v; }\n"
                                        "}\n";
    CPPL_CHECK_EQ(format_text(input), kExport + "extern \"C\" EXPORT_API verified int g(int v)\n"
                                                "    expects (v >= 0)\n"
                                                "{\n"
                                                "    return v;\n"
                                                "}\n"
                                                "extern \"C\" {\n"
                                                "EXPORT_API verified int c(int v)\n"
                                                "    expects (v >= 0)\n"
                                                "{\n"
                                                "    return v;\n"
                                                "}\n"
                                                "}\n");
}

// The declaration begins with the macro, or with a specifier before it, wherever
// its keyword stands, and its template header above that one.
CPPL_TEST(macro_beside_another_specifier_begins_the_declaration) {
    const std::string input = kExport +
                              "template <typename T> verified T s(T v) ensures (result == v);\n"
                              "template <typename T> EXPORT_API static verified T t(T v) ensures (result == v);\n"
                              "template <typename T> static EXPORT_API verified T u(T v) ensures (result == v);\n";
    CPPL_CHECK_EQ(format_text(input), kExport + "template <typename T>\n"
                                                "verified T s(T v)\n"
                                                "    ensures (result == v);\n"
                                                "template <typename T>\n"
                                                "EXPORT_API static verified T t(T v)\n"
                                                "    ensures (result == v);\n"
                                                "template <typename T>\n"
                                                "static EXPORT_API verified T u(T v)\n"
                                                "    ensures (result == v);\n");
}

CPPL_TEST(macro_before_a_member_or_a_template_lays_out_as_without_it) {
    const std::string input = kExport + "struct S {\n"
                                        "    EXPORT_API verified int m(int v) const expects (v >= 0) { return v; }\n"
                                        "};\n"
                                        "template <typename T> EXPORT_API verified T t(T v) expects (v >= 0) "
                                        "{ return v; }\n";
    CPPL_CHECK_EQ(format_text(input), kExport + "struct S {\n"
                                                "    EXPORT_API verified int m(int v) const\n"
                                                "        expects (v >= 0)\n"
                                                "    {\n"
                                                "        return v;\n"
                                                "    }\n"
                                                "};\n"
                                                "template <typename T>\n"
                                                "EXPORT_API verified T t(T v)\n"
                                                "    expects (v >= 0)\n"
                                                "{\n"
                                                "    return v;\n"
                                                "}\n");
}

CPPL_TEST(template_header_range_breaks_before_the_leading_macro_in_one_pass) {
    // A range gets only one pass. The contract still shares the line when
    // clang-format sees it, so it cannot supply the break for a multiline body.
    const std::string header = kExport + "template <typename T>";
    const std::string declaration = "EXPORT_API verified T id(T x) ensures (result == x) { return x; }\n";
    const std::string input = header + " " + declaration;
    const auto formatted = format_ranges_text(input, {source::ByteSpan{header.size(), 1}});
    CPPL_CHECK(formatted.starts_with(header + "\nEXPORT_API verified T id(T x)"));
}

CPPL_TEST(on_type_formatting_reaches_a_clause_a_macro_leads) {
    const std::string input = kExport + "EXPORT_API verified int f(int v) expects(v>=0)\n{\n    return v;\n}\n";
    const std::size_t position = input.find("(v>=0)") + std::string("(v>=0)").size();
    CPPL_CHECK_EQ(format_on_type_text(input, position, ")"), kExport + "EXPORT_API verified int f(int v)\n"
                                                                       "    expects (v >= 0)\n"
                                                                       "{\n"
                                                                       "    return v;\n"
                                                                       "}\n");
}

// -----------------------------------------------------------------------------
// Left as written
// -----------------------------------------------------------------------------

// The macro is defined in a header, so the formatter cannot see what it
// expands to: the declaration keeps every byte, its uncanonical spacing and
// joined brace included, while the C++ around it is still formatted.
CPPL_TEST(macro_the_file_does_not_define_leaves_its_declaration_exactly_as_written) {
    const std::string declaration = "EXPORT_API  verified int f(int v) expects(v>=0)\n"
                                    "        ensures (result >= 0) { return   v; }\n";
    const std::string input = "#include \"export.h\"\n"
                              "\n"
                              "int   before();\n" +
                              declaration + "int   after();\n";
    CPPL_CHECK_EQ(format_text(input), "#include \"export.h\"\n"
                                      "\n"
                                      "int before();\n" +
                                          declaration + "int after();\n");
}

CPPL_TEST(macro_unseen_before_pure_unsafe_a_member_or_a_template_leaves_it_as_written) {
    const std::string input = "EXPORT_API pure int h(int v) expects(v>=0) { return v; }\n"
                              "extern \"C\" EXPORT_API unsafe int u(int v) { return v; }\n"
                              "struct S {\n"
                              "  EXPORT_API verified int m(int v) const expects(v>=0) {return v;}\n"
                              "};\n"
                              "template<typename T>\n"
                              "EXPORT_API verified T t(T v) expects(v>=0) { return v; }\n";
    CPPL_CHECK_EQ(format_text(input), input);
}

// A function-like macro, a definition that is not what CPPL reads past, and a
// definition naming a macro the file does not define each hide what the
// declaration is.
CPPL_TEST(macro_whose_definition_is_not_read_past_leaves_its_declaration_as_written) {
    const std::string definitions = "#define CALL_API(visibility) __attribute__((visibility(#visibility)))\n"
                                    "#define TYPE_API int\n"
                                    "#define OPEN_API namespace api {\n"
                                    "#define OUTER_API HEADER_API\n"
                                    "#ifdef SHARED\n"
                                    "#define MIXED_API __attribute__((visibility(\"default\")))\n"
                                    "#else\n"
                                    "#define MIXED_API int\n"
                                    "#endif\n"
                                    "\n";
    const std::string declarations = "CALL_API(default) verified int a(int v) expects(v>=0) { return v; }\n"
                                     "TYPE_API verified int b(int v) expects(v>=0) { return v; }\n"
                                     "OPEN_API verified int c(int v) expects(v>=0) { return v; }\n"
                                     "OUTER_API verified int d(int v) expects(v>=0) { return v; }\n"
                                     "MIXED_API verified int e(int v) expects(v>=0) { return v; }\n";
    const std::string input = definitions + declarations;
    CPPL_CHECK_EQ(format_text(input), input);
}

// Nearest negatives: a word before `verified` or `pure` where no declaration
// of C++L follows is ordinary C++, and is formatted as C++.
CPPL_TEST(word_before_verified_without_a_declaration_is_ordinary_cpp) {
    const std::string input = "Foo   verified ;\n"
                              "bool verified = ready (  );\n"
                              "int pure (int);\n";
    CPPL_CHECK_EQ(format_text(input), "Foo verified;\n"
                                      "bool verified = ready();\n"
                                      "int pure(int);\n");
}
