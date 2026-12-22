// Formatter tests (formatter_test): the connectives `==>` and `<==>` and
// repeated contract clauses (GRAMMAR.md 29, 30, 33, 49). Layout changes only
// whitespace: a connective stays whole and spaced, the written grouping is
// kept, and each repeated clause keeps its own line in source order.

#include "cppl/formatter/format.hpp"
#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <string>

using namespace formatter_test_detail;

using namespace cppl;

namespace {

// The text with every whitespace byte removed: what formatting may not change.
std::string without_whitespace(const std::string& text) {
    std::string out;
    for (const char c : text) {
        if (c != ' ' && c != '\n' && c != '\t' && c != '\r')
            out += c;
    }
    return out;
}

} // namespace

CPPL_TEST(connectives_are_spaced_and_kept_whole_in_a_law) {
    const std::string input = "law swap(bool a,bool b) expects(a||b) proves((a==>b)<==>(!a||b));\n";
    CPPL_CHECK_EQ(format_text(input), "law swap(bool a, bool b)\n"
                                      "    expects (a || b)\n"
                                      "    proves ((a ==> b) <==> (!a || b));\n");
}

CPPL_TEST(a_right_associated_chain_gets_no_parentheses) {
    const std::string input = "law chain(bool a,bool b,bool c) expects(a==>b==>c) proves(b==>a==>c);\n";
    CPPL_CHECK_EQ(format_text(input), "law chain(bool a, bool b, bool c)\n"
                                      "    expects (a ==> b ==> c)\n"
                                      "    proves (b ==> a ==> c);\n");
}

CPPL_TEST(written_grouping_of_connectives_is_kept) {
    const std::string input = "law grouped(bool a,bool b,bool c) proves(((a<==>b))<==>(c==>(a&&b)));\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("proves (((a <==> b)) <==> (c ==> (a && b)));\n") != std::string::npos);
    CPPL_CHECK_EQ(without_whitespace(formatted), without_whitespace(input));
}

// `->` is C++ member access in every clause, laid out by clang-format.
CPPL_TEST(member_access_beside_an_implication_stays_cpp) {
    const std::string input = "struct Cell { int ready; };\n"
                              "verified int peek(const Cell* p) expects(p!=nullptr==>p->ready>=0) "
                              "ensures(p!=nullptr==>result==p -> ready);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("    expects (p != nullptr ==> p->ready >= 0)\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    ensures (p != nullptr ==> result == p->ready);\n") != std::string::npos);
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

CPPL_TEST(equivalence_in_a_mathematical_law_is_spaced) {
    const std::string input = "law same(@Prop P,@Prop Q) expects(P<==>Q) proves(Q<==>P);\n";
    CPPL_CHECK_EQ(format_text(input), "law same(@Prop P, @Prop Q)\n"
                                      "    expects (P <==> Q)\n"
                                      "    proves (Q <==> P);\n");
}

// A long proposition is broken after a connective or a conjunction, never
// inside a connective, and the broken lines keep every token as written.
CPPL_TEST(a_long_implication_breaks_without_parting_a_connective) {
    const std::string input = "verified int pick(int value, int divisor) expects(divisor>=2) "
                              "ensures((value>=0&&2*(value%divisor)>=divisor==>result==value/divisor+1)&&"
                              "(value<0&&2*(value%divisor)<=-divisor==>result==value/divisor-1)&&"
                              "(2*(value%divisor)<divisor==>result==value/divisor));\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK_EQ(without_whitespace(formatted), without_whitespace(input));
    CPPL_CHECK(formatted.find("== >") == std::string::npos);
    CPPL_CHECK(formatted.find("==\n") == std::string::npos);
    CPPL_CHECK(formatted.find("    ensures ((value >= 0 && 2 * (value % divisor) >= divisor ==> result == value / "
                              "divisor + 1) &&\n") != std::string::npos);
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

CPPL_TEST(connectives_written_apart_are_not_joined) {
    // `== >` is two C++ tokens, no connective: formatting must not create one.
    const std::string input = "verified bool f(int a,int b) ensures(result==(a>b));\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("==>") == std::string::npos);
    CPPL_CHECK(formatted.find("ensures (result == (a > b));") != std::string::npos);
}

// GRAMMAR.md 6: `expects` and `ensures` may each be written several times.
// Every clause keeps a line of its own, and clauses of one kind keep their
// source order.
CPPL_TEST(repeated_clauses_each_keep_a_line_in_source_order) {
    const std::string input =
        "verified int calculate(int a,int b) expects(a>=0) expects(b>0) ensures(result>=a) ensures(result>=b);\n";
    const std::string expected = "verified int calculate(int a, int b)\n"
                                 "    expects (a >= 0)\n"
                                 "    expects (b > 0)\n"
                                 "    ensures (result >= a)\n"
                                 "    ensures (result >= b);\n";
    CPPL_CHECK_EQ(format_text(input), expected);
    CPPL_CHECK_EQ(format_text(expected), expected);
}

CPPL_TEST(repeated_law_premises_keep_their_order) {
    const std::string input = "law twice(@N x,@N y) expects(a:x==y) expects(b:y==@N(3)) proves(x==@N(3));\n";
    const std::string expected = "law twice(@N x, @N y)\n"
                                 "    expects (a : x == y)\n"
                                 "    expects (b : y == @N(3))\n"
                                 "    proves (x == @N(3));\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK_EQ(without_whitespace(formatted), without_whitespace(input));
    CPPL_CHECK(formatted.find("expects (a") < formatted.find("expects (b"));
    CPPL_CHECK_EQ(format_text(formatted), formatted);
    CPPL_CHECK_EQ(format_text(expected), expected);
}

CPPL_TEST(repeated_clauses_on_a_definition_keep_the_body_brace_on_its_own_line) {
    const std::string input = "verified int f(int a) expects(a>0) expects(a<9) ensures(result==a) ensures(result>0)"
                              "{return a;}\n";
    CPPL_CHECK_EQ(format_text(input), "verified int f(int a)\n"
                                      "    expects (a > 0)\n"
                                      "    expects (a < 9)\n"
                                      "    ensures (result == a)\n"
                                      "    ensures (result > 0)\n"
                                      "{\n"
                                      "    return a;\n"
                                      "}\n");
}

CPPL_TEST(a_comment_between_repeated_clauses_stays_before_its_clause) {
    const std::string input = "verified int f(int a)\n"
                              "    expects (a > 0)\n"
                              "    // the upper bound\n"
                              "    expects (a < 9)\n"
                              "    ensures (result == a);\n";
    const formatter::FormatResult result = document_result(input);
    CPPL_CHECK(result.ok);
    CPPL_CHECK(result.edits.empty());
}

CPPL_TEST(every_formatted_connective_unit_is_idempotent) {
    for (const std::string& input : {
             std::string("law a(bool p,bool q) proves(p==>q==>p);\n"),
             std::string("law b(@Prop P,@Prop Q,@Prop R) expects((P==>Q)&&(Q==>R)) proves(P==>R);\n"),
             std::string("verified bool c(bool a,bool b) ensures(result<==>(a&&b)){return a&&b;}\n"),
             std::string("verified int d(int x) expects(x>0) expects(x<100) ensures(x>50==>result>50) "
                         "ensures(x<=50==>result<=50){return x;}\n"),
         }) {
        const std::string once = format_text(input);
        CPPL_CHECK_EQ(format_text(once), once);
        CPPL_CHECK_EQ(without_whitespace(once), without_whitespace(input));
    }
}
