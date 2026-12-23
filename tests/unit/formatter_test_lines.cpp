// Formatter tests (formatter_test): line endings. A document ends its lines in
// LF or in CR LF; its layout is the same, and every line of it ends as most do.

#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <cstddef>
#include <filesystem>
#include <string>

using namespace formatter_test_detail;

using namespace cppl;

namespace {

// `text`, whose lines end in LF, with CR LF for every LF, or for all but every
// `period`-th one.
std::string crlf(const std::string& text, std::size_t period = 0) {
    std::string out;
    std::size_t line = 0;
    for (const char c : text) {
        if (c == '\n' && (period == 0 || ++line % period != 0)) {
            out += '\r';
        }
        out += c;
    }
    return out;
}

// `text`, whose lines end in LF, with CR LF for every third one.
std::string some_crlf(const std::string& text) {
    std::string out;
    std::size_t line = 0;
    for (const char c : text) {
        if (c == '\n' && ++line % 3 == 0) {
            out += '\r';
        }
        out += c;
    }
    return out;
}

// Out of layout, with a line break wherever the formatter writes, moves or
// copies one: in a contract, a proof, a loop and a split, behind and inside
// comments, in macros of several lines and in a raw string of an arm.
const std::string kUnit = "#define TWO(x,y) \\\n"
                          " int x;\\\n"
                          "   int y\n"
                          "#define HOLDS(x) \\\n"
                          "  ensures ((x) ==>  (x))\n"
                          "enum class Flag{on,off};\n"
                          "template<class T> pure T same(T x) ensures(result==x) // the same\n"
                          "{return x;}\n"
                          "law reflexive(int a)\n"
                          "// of every value\n"
                          "proves(a==a);\n"
                          "proof p(int a) proves(a==a){\n"
                          "let h\n"
                          ":a==a\n"
                          "=reflexive(a);\n"
                          "exact h;}\n"
                          "verified int f(Flag f,int n) ensures // the result\n"
                          "(result==0){\n"
                          "/* one\n"
                          "   two */\n"
                          "while(n>0) invariant(n==n) decreases(n){n=n-1;}\n"
                          "cases f\n"
                          "{Flag::on=>{const char* s=R\"(a\n"
                          "  b)\";\n"
                          "/* three\n"
                          "   four */ return 0;} Flag::off=>{return 0;}}\n"
                          "}\n";

} // namespace

CPPL_TEST(a_document_with_cr_lf_is_laid_out_as_one_with_lf) {
    CPPL_CHECK_EQ(formatted_once(crlf(kUnit)), crlf(formatted_once(kUnit)));
}

#ifdef CPPL_TEST_FIXTURES_DIR
CPPL_TEST(every_unformatted_fixture_with_cr_lf_is_laid_out_as_with_lf) {
    std::size_t units = 0;
    for (const auto& entry :
         std::filesystem::directory_iterator(std::string(CPPL_TEST_FIXTURES_DIR) + "/negative/format")) {
        if (entry.path().extension() == ".cpp") {
            const std::string unit = read_file(entry.path().string());
            CPPL_CHECK_EQ(format_text(crlf(unit)), crlf(format_text(unit)));
            ++units;
        }
    }
    CPPL_CHECK(units >= 9);
}
#endif

// Whatever a line ends with is one new-line to C++, in a raw string too, so
// the odd ones are written as the others, in a line the layout leaves alone as
// in one it moves.
CPPL_TEST(every_line_of_a_document_ends_as_most_of_them_do) {
    const std::string formatted = formatted_once(kUnit);
    CPPL_CHECK_EQ(formatted_once(crlf(kUnit, 3)), crlf(formatted));
    CPPL_CHECK_EQ(formatted_once(crlf(formatted, 3)), crlf(formatted));
    CPPL_CHECK_EQ(formatted_once(some_crlf(kUnit)), formatted);
    CPPL_CHECK_EQ(formatted_once(some_crlf(formatted)), formatted);
    // As many of one as of the other.
    CPPL_CHECK_EQ(formatted_once("int a;\r\nint b;\n"), "int a;\nint b;\n");
    CPPL_CHECK_EQ(formatted_once("int a;\nint b;\r\n"), "int a;\nint b;\n");
    // A carriage return that no line feed follows is kept where it stands.
    CPPL_CHECK_EQ(formatted_once("int a;\r\n/* b\rc */\r\nint  d;\r\n"), "int a;\r\n/* b\rc */\r\nint d;\r\n");
}

CPPL_TEST(a_range_of_a_document_with_cr_lf_is_the_range_the_request_names) {
    const std::string before = "int a( int x );\r\nint b( int x );\r\n";
    const std::string after = "int d( int x );\nint e( int x );\r\nint g( int x );\r\n";
    const std::string text = before + "pure int c(int x) ensures(result==x) {\nreturn x;}\r\n" + after;
    const std::string laid_out = "pure int c(int x)\r\n    ensures (result == x)\r\n{\r\n    return x;\r\n}\r\n";
    const std::size_t clause = text.find("ensures");
    CPPL_CHECK_EQ(format_ranges_text(text, {source::ByteSpan{clause, text.find('}') - clause}}),
                  before + laid_out + after);
    // A range that ends between the two bytes of a line's end, and one that
    // begins there.
    CPPL_CHECK_EQ(format_ranges_text(text, {source::ByteSpan{0, text.find('\n')}}),
                  "int a(int x);" + text.substr(text.find('\r')));
    CPPL_CHECK_EQ(format_ranges_text(text, {source::ByteSpan{text.find('\n'), 3}}),
                  "int a(int x);\r\nint b(int x);" + text.substr(before.size() - 2));
}

CPPL_TEST(typing_in_a_document_with_cr_lf_formats_what_it_does_in_one_with_lf) {
    const std::string clause = "pure int f(int x)\n\n\n    ensures(result==x)\n{\n\n\n    return x;\n}\n";
    const std::string laid_out = format_on_type_text(clause, clause.find(")\n{") + 1, ")");
    CPPL_CHECK(laid_out.find("ensures (result == x)\n{") != std::string::npos);
    const std::string written = crlf(clause);
    CPPL_CHECK_EQ(format_on_type_text(written, written.find(")\r\n{") + 1, ")"), crlf(laid_out));
    // An empty line holds nothing to format.
    CPPL_CHECK_EQ(format_on_type_text(written, written.find("{\r\n") + 3, "\n"), written);
    // Of a statement, its line alone.
    const std::string statement = "int f( int x ) {\r\n    return  x;\r\n}\r\n";
    CPPL_CHECK_EQ(format_on_type_text(statement, statement.find(';') + 1, ";"),
                  "int f( int x ) {\r\n    return x;\r\n}\r\n");
}

CPPL_TEST(check_style_accepts_a_canonical_clause_with_cr_lf) {
    const std::string canonical = formatted_once("verified int f(int n) expects // why\n(n>=0){return n;}\n");
    CPPL_CHECK(style_diagnostics(canonical).empty());
    CPPL_CHECK(style_diagnostics(crlf(canonical)).empty());
}
