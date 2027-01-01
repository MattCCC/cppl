// Formatter tests (formatter_test): what a configuration may ask of clang-format
// (GRAMMAR.md 49). Each setting that is white space applies; whatever changes a
// token or a comment does not.

#include "cppl/driver/scratch.hpp"
#include "cppl/formatter/format.hpp"
#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <cstddef>
#include <filesystem>
#include <string>
#include <vector>

using namespace formatter_test_detail;

using namespace cppl;

namespace {

// `text`, the document `path`, laid out by the configuration `style`, which
// changes nothing the second time.
std::string laid_out_by(const std::string& style, const std::string& text, const std::string& path = "") {
    const driver::ScratchDirectory scratch;
    formatter::FormatRequest request = make_request(text);
    request.virtual_path = path;
    request.style_config = (scratch.path() / "asked.clang-format").string();
    CPPL_CHECK(driver::write_scratch_file(request.style_config, style));
    const formatter::FormatResult once = formatter::format_document(request);
    CPPL_CHECK(once.ok);
    request.text = apply_edits(text, once.edits);
    CPPL_CHECK_EQ(without_whitespace(request.text), without_whitespace(text));
    CPPL_CHECK(formatter::format_document(request).edits.empty());
    return request.text;
}

// What a clang-format answers: the `length` bytes from `offset` replaced.
struct Answer {
    std::size_t offset = 0;
    std::size_t length = 0;
    std::string replacement;
};

// `text` laid out by a clang-format that gives `answer` whatever it is asked.
std::string laid_out_by_a_tool(const std::string& text, const Answer& answer) {
    const driver::ScratchDirectory scratch;
    const std::filesystem::path tool = scratch.path() / "answers";
    CPPL_CHECK(driver::write_scratch_file(
        tool, "#!/bin/sh\necho \"<replacement offset='" + std::to_string(answer.offset) + "' length='" +
                  std::to_string(answer.length) + "'>" + answer.replacement + "</replacement>\"\n"));
    std::filesystem::permissions(tool, std::filesystem::perms::owner_all);
    formatter::FormatRequest request = make_request(text);
    request.clang_format = tool.string();
    const formatter::FormatResult result = formatter::format_document(request);
    CPPL_CHECK(result.ok);
    return apply_edits(text, result.edits);
}

} // namespace

CPPL_TEST(a_configuration_sorts_no_directive_and_no_declaration) {
    CPPL_CHECK_EQ(laid_out_by("SortIncludes: CaseSensitive\nIncludeBlocks: Regroup\n",
                              "#include   \"z.hpp\"\n#include \"a.hpp\"\n#include   <vector>\n"),
                  "#include \"z.hpp\"\n#include \"a.hpp\"\n#include <vector>\n");
    CPPL_CHECK_EQ(
        laid_out_by("SortUsingDeclarations: LexicographicNumeric\n", "using   std::vector;\nusing   std::array;\n"),
        "using std::vector;\nusing std::array;\n");
}

CPPL_TEST(a_configuration_writes_and_moves_no_comment) {
    CPPL_CHECK_EQ(laid_out_by("FixNamespaceComments: true\nShortNamespaceLines: 0\n",
                              "namespace a {\nint   x;\n}\n\n\n\nnamespace b {\nint   y;\n}   // namespace c\n"),
                  "namespace a {\nint x;\n}\n\nnamespace b {\nint y;\n} // namespace c\n");
    CPPL_CHECK_EQ(laid_out_by("ReflowComments: Always\nColumnLimit: 30\n",
                              "    // a line comment longer than its line\n"
                              "int   x;\n"
                              "    /* a block comment longer than its line\n"
                              "       and than the next one, which it goes on over */\n"
                              "int   y;\n"),
                  "// a line comment longer than its line\n"
                  "int x;\n"
                  "/* a block comment longer than its line\n"
                  "   and than the next one, which it goes on over */\n"
                  "int y;\n");
    CPPL_CHECK_EQ(
        laid_out_by("SpacesInLineCommentPrefix:\n  Minimum: 1\n  Maximum: 1\n", "//near\n//    far\nint   x;\n"),
        "//near\n//    far\nint x;\n");
}

CPPL_TEST(a_configuration_parts_and_rewrites_no_literal) {
    CPPL_CHECK_EQ(laid_out_by("BreakStringLiterals: true\nColumnLimit: 30\n",
                              "auto   text=\"a literal longer than its line\";\n"),
                  "auto text =\n    \"a literal longer than its line\";\n");
    CPPL_CHECK_EQ(laid_out_by("IntegerLiteralSeparator:\n  Binary: 4\n  Decimal: 3\n  Hex: 2\n",
                              "auto   x=0b10101010+1234567+0xabcdef;\n"),
                  "auto x = 0b10101010 + 1234567 + 0xabcdef;\n");
    CPPL_CHECK_EQ(laid_out_by("NumericLiteralCase:\n  ExponentLetter: Upper\n  HexDigit: Upper\n  Prefix: Upper\n"
                              "  Suffix: Upper\n",
                              "auto   x=1e5+0xabu;\n"),
                  "auto x = 1e5 + 0xabu;\n");
    CPPL_CHECK_EQ(laid_out_by("RawStringFormats:\n  - Language: Cpp\n    Delimiters: ['cc']\n"
                              "    CanonicalDelimiter: 'cpp'\n    BasedOnStyle: LLVM\n",
                              "auto   x=R\"cc(int   x=1;)cc\";\n#define X   R\"cc(int   x=1;)cc\"\n"),
                  "auto x = R\"cc(int   x=1;)cc\";\n#define X R\"cc(int   x=1;)cc\"\n");
}

// The same inside C++L: in the statement of an arm and in a predicate, where
// the C++ between is laid out apart from the rest.
CPPL_TEST(a_configuration_parts_no_literal_in_an_arm_or_a_predicate) {
    const std::string style = "BreakStringLiterals: true\nColumnLimit: 40\n";
    const std::string literal = "\"a literal that is longer than the line it stands on\"";
    const std::string original = "\"ab\"";
    const std::vector<std::string> texts = {
        "proof p(unsigned n) proves(n==n){\ninduction n{zero=>{exact named(n*n,\"ab\");}\n"
        "successor(m)=>{exact h;}}\n}\n",
        "law same(T x) proves(x!=\"ab\");\n",
        "type A=T where(self!=\"ab\");\n",
    };
    for (const std::string& text : texts) {
        std::string wide = text;
        wide.replace(text.find(original), original.size(), literal);
        CPPL_CHECK(laid_out_by(style, wide).contains(literal));
        for (std::size_t offset = 0; offset < text.size() + 60; ++offset) {
            const std::string out = laid_out_by_a_tool(text, {.offset = offset, .length = 1, .replacement = "Z"});
            CPPL_CHECK_EQ(without_whitespace(out), without_whitespace(text));
        }
    }
}

CPPL_TEST(a_configuration_adds_drops_and_moves_no_token) {
    CPPL_CHECK_EQ(laid_out_by("InsertBraces: true\n", "int f(int a){if(a)return 1;return 0;}\n"),
                  "int f(int a) {\n  if (a)\n    return 1;\n  return 0;\n}\n");
    CPPL_CHECK_EQ(laid_out_by("RemoveBracesLLVM: true\n", "int f(int a){if(a){return 1;}return 0;}\n"),
                  "int f(int a) {\n  if (a) {\n    return 1;\n  }\n  return 0;\n}\n");
    CPPL_CHECK_EQ(laid_out_by("RemoveSemicolon: true\n", "int f(int a){\nreturn a;\n}   ;\n"),
                  "int f(int a) { return a; };\n");
    CPPL_CHECK_EQ(laid_out_by("RemoveParentheses: ReturnStatement\n", "int f(int a){\nreturn   (a);\n}\n"),
                  "int f(int a) { return (a); }\n");
    CPPL_CHECK_EQ(laid_out_by("QualifierAlignment: Left\n", "int   const   x=1;\n"), "int const x = 1;\n");
    CPPL_CHECK_EQ(laid_out_by("EnumTrailingComma: Insert\n", "enum   E{a,b   };\n"), "enum E { a, b };\n");
    CPPL_CHECK_EQ(laid_out_by("EnumTrailingComma: Remove\n", "enum   E{a,b   ,};\n"), "enum E {\n  a,\n  b,\n};\n");
    CPPL_CHECK_EQ(laid_out_by("Standard: c++03\n", "A<B<int>>   x;\n"), "A<B<int>> x;\n");
    // clang-format orders the attributes and spaces them in one edit, which is
    // left out whole.
    CPPL_CHECK_EQ(laid_out_by("ObjCPropertyAttributeOrder: [nonatomic, copy]\n",
                              "@interface   A\n@property(copy,nonatomic)   id   x;\n@end\n", "unit.mm"),
                  "@interface A\n@property(copy,nonatomic) id x;\n@end\n");
}

// A predicate is laid out by a run of its own, and by the same configuration.
CPPL_TEST(a_configuration_changes_no_token_of_a_predicate) {
    CPPL_CHECK_EQ(laid_out_by("IntegerLiteralSeparator:\n  Decimal: 3\nNumericLiteralCase:\n  Suffix: Upper\n"
                              "RemoveParentheses: MultipleParentheses\nIndentWidth: 4\n",
                              "verified unsigned f(unsigned x) expects(((x))<1234567u) {return x;}\n"
                              "type Small=unsigned where(((self))<1234567u);\n"),
                  "verified unsigned f(unsigned x)\n"
                  "    expects (((x)) < 1234567u)\n"
                  "{\n"
                  "    return x;\n"
                  "}\n"
                  "type Small = unsigned where (((self)) < 1234567u);\n");
}

CPPL_TEST(a_configurations_other_settings_apply) {
    CPPL_CHECK_EQ(laid_out_by("IndentWidth: 3\nPointerAlignment: Middle\nSpaceBeforeParens: Always\n"
                              "AllowShortFunctionsOnASingleLine: None\nSortIncludes: CaseSensitive\n",
                              "int f(int*a){return g(*a);}\n"),
                  "int f (int * a) {\n   return g (*a);\n}\n");
}

// A configuration takes settings from those of the directories above its own, as
// it does for clang-format, in C++ and in a predicate.
CPPL_TEST(a_configuration_inherits_from_the_directories_above_it) {
    const driver::ScratchDirectory scratch;
    const std::filesystem::path below = scratch.path() / "below";
    std::filesystem::create_directory(below);
    CPPL_CHECK(driver::write_scratch_file(scratch.path() / ".clang-format",
                                          "ContinuationIndentWidth: 6\nPointerAlignment: Left\n"));
    formatter::FormatRequest request = make_request("int   *p;\ntype A=int where(self>0&&self<100000);\n");
    request.style_config = (below / "asked.clang-format").string();
    CPPL_CHECK(
        driver::write_scratch_file(request.style_config, "BasedOnStyle: InheritParentConfig\nColumnLimit: 40\n"));
    const formatter::FormatResult result = formatter::format_document(request);
    CPPL_CHECK(result.ok);
    CPPL_CHECK_EQ(apply_edits(request.text, result.edits), "int* p;\n"
                                                           "type A = int\n"
                                                           "      where (self > 0 && self < 100000);\n");
}

// Every line of a document ends as most of its lines do, which no configuration
// decides.
CPPL_TEST(a_configuration_does_not_decide_how_lines_end) {
    for (const std::string style : {"LineEnding: CRLF\n", "LineEnding: LF\n"}) {
        CPPL_CHECK_EQ(laid_out_by(style, "int   x;\nverified int f(int   a) ensures(result==a);\n"),
                      "int x;\nverified int f(int a)\n    ensures (result == a);\n");
        CPPL_CHECK_EQ(laid_out_by(style, "int   x;\r\nverified int f(int   a) ensures(result==a);\r\n"),
                      "int x;\r\nverified int f(int a)\r\n    ensures (result == a);\r\n");
    }
}

// Whatever clang-format answers, an edit that writes, drops or changes a visible
// character is left out, and so is one inside a token, whose white space is its
// own; one beyond the end of the document is none.
CPPL_TEST(an_answer_that_changes_more_than_white_space_is_left_out) {
    const std::string text = "int  x = 1;\n#define TEXT \"a  b\"\n";
    CPPL_CHECK_EQ(laid_out_by_a_tool(text, {.offset = 3, .length = 2, .replacement = " "}),
                  "int x = 1;\n#define TEXT \"a  b\"\n");
    const std::vector<Answer> refused = {{.offset = 0, .length = 0, .replacement = "// x"},
                                         {.offset = 3, .length = 2, .replacement = " const "},
                                         {.offset = 5, .length = 1, .replacement = ""},
                                         {.offset = 5, .length = 1, .replacement = "y"},
                                         {.offset = text.find("  b"), .length = 2, .replacement = " "},
                                         {.offset = text.size() + 1, .length = 0, .replacement = " "},
                                         {.offset = text.size(), .length = 1, .replacement = " "}};
    for (const Answer& answer : refused) {
        CPPL_CHECK_EQ(laid_out_by_a_tool(text, answer), text);
    }
}

// A backslash that continues a line is white space, which an edit may take.
CPPL_TEST(an_answer_may_join_the_lines_of_a_directive) {
    const std::string text = "#define ONE(a) \\\n    (a)\n";
    CPPL_CHECK_EQ(laid_out_by_a_tool(text, {.offset = 14, .length = 7, .replacement = " "}), "#define ONE(a) (a)\n");
    CPPL_CHECK_EQ(apply_edits(text, formatter::format_document(make_request(text)).edits), "#define ONE(a) (a)\n");
}

CPPL_TEST(a_configuration_that_cannot_be_read_is_reported) {
    const driver::ScratchDirectory scratch;
    formatter::FormatRequest request = make_request("int   x;\n");
    request.style_config = (scratch.path() / "absent").string();
    const formatter::FormatResult result = formatter::format_document(request);
    CPPL_CHECK(!result.ok);
    CPPL_CHECK(result.edits.empty());
    CPPL_CHECK_EQ(result.diagnostics.size(), std::size_t{1});
    CPPL_CHECK(result.diagnostics.front().message.contains("could not read the style '" + request.style_config + "'"));
}
