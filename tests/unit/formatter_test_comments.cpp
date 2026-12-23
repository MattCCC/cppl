// Formatter tests (formatter_test): comments inside the constructs the C++L
// layer writes out anew. None is dropped, and each keeps its place: on the
// line it shares, or on a line of its own.

#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <string>

using namespace formatter_test_detail;

using namespace cppl;

// SPEC: CONTRACT-003 CONTRACT-024
// On the line of the declarator, after a clause, on lines of their own before
// and after a clause, and between a clause's keyword and its '('. A block
// comment that goes on over lines moves whole, so its lines keep their
// distance.
CPPL_TEST(comments_around_clauses_keep_their_place) {
    CPPL_CHECK_EQ(formatted_once("verified int f(int x) /* a */ // b\n"
                                 "  // c\n"
                                 "      /* d,\n"
                                 "         e */\n"
                                 " expects /* f */(x>0)  /* g */ expects(x<9) // h\n"
                                 "        // i\n"
                                 "\n"
                                 "  ensures // j\n"
                                 "(result==x)// k\n"
                                 "// l\n"
                                 "{return x;}\n"),
                  "verified int f(int x) /* a */ // b\n"
                  "    // c\n"
                  "    /* d,\n"
                  "       e */\n"
                  "    expects /* f */ (x > 0) /* g */\n"
                  "    expects (x < 9) // h\n"
                  "    // i\n"
                  "    ensures // j\n"
                  "        (result == x) // k\n"
                  "    // l\n"
                  "{\n"
                  "    return x;\n"
                  "}\n");
}

// SPEC: CONTRACT-003
// A block comment is one comment whatever it holds: two slashes in it, as in
// an address, begin no line comment.
CPPL_TEST(an_address_in_a_block_comment_between_clauses_is_kept_whole) {
    CPPL_CHECK_EQ(formatted_once("verified int f(int x)\n"
                                 "    expects (x > 0) /* see http://example.com */ ensures (result == x)\n"
                                 "{\n"
                                 "    return x;\n"
                                 "}\n"),
                  "verified int f(int x)\n"
                  "    expects (x > 0) /* see http://example.com */\n"
                  "    ensures (result == x)\n"
                  "{\n"
                  "    return x;\n"
                  "}\n");
}

// SPEC: CONTRACT-003
// What follows a line comment would be part of it on the same line, so a ';'
// and a constructor's mem-initializers begin the next one. A block comment
// ends on its line, and the ';' follows it there.
CPPL_TEST(what_follows_a_line_comment_after_the_last_clause_begins_a_line) {
    CPPL_CHECK_EQ(formatted_once("law a(int x) proves(x==x) // of itself\n;\n"
                                 "law b(int x) proves(x==x) /* of itself */ ;\n"
                                 "struct S {\n"
                                 "    int v;\n"
                                 "    verified S(int x) expects(x>0) // positive\n"
                                 "        : v(x) {}\n"
                                 "};\n"),
                  "law a(int x)\n"
                  "    proves (x == x) // of itself\n"
                  "    ;\n"
                  "law b(int x)\n"
                  "    proves (x == x) /* of itself */;\n"
                  "struct S {\n"
                  "    int v;\n"
                  "    verified S(int x)\n"
                  "        expects (x > 0) // positive\n"
                  "        : v(x) {}\n"
                  "};\n");
}

// SPEC: CONTRACT-003
// Clauses written out of the grammar's order are put in it, each with the
// comments before it and on its line, and a line comment that so comes last
// takes nothing after it.
CPPL_TEST(a_clause_put_in_order_takes_its_comments_along) {
    const std::string input = "law l(int x)\n"
                              "    // the claim\n"
                              "    proves (x == x) // for every x\n"
                              "    // the premise\n"
                              "    expects (x > 0);\n";
    const std::string once = format_text(input);
    CPPL_CHECK_EQ(once, "law l(int x)\n"
                        "    // the premise\n"
                        "    expects (x > 0)\n"
                        "    // the claim\n"
                        "    proves (x == x) // for every x\n"
                        "    ;\n");
    CPPL_CHECK_EQ(format_text(once), once);
}

// A loop's clauses and a proof's `proves` keep their comments as a
// function's clauses do.
CPPL_TEST(comments_around_a_loops_clauses_and_a_proofs_claim_keep_their_place) {
    CPPL_CHECK_EQ(formatted_once("verified unsigned f(unsigned n) ensures(result==0u){\n"
                                 "    while (n>0u) // until empty\n"
                                 "    // nothing is known\n"
                                 "    invariant(true) /* ever */ decreases(n) // by one\n"
                                 "    { --n; }\n"
                                 "    return n;\n"
                                 "}\n"
                                 "proof p(int x) // the claim\n"
                                 "// about x\n"
                                 "proves /* that */ (x==x) // of itself\n"
                                 "{refl;}\n"),
                  "verified unsigned f(unsigned n)\n"
                  "    ensures (result == 0u)\n"
                  "{\n"
                  "    while (n > 0u) // until empty\n"
                  "        // nothing is known\n"
                  "        invariant (true) /* ever */\n"
                  "        decreases (n) // by one\n"
                  "    {\n"
                  "        --n;\n"
                  "    }\n"
                  "    return n;\n"
                  "}\n"
                  "proof p(int x) // the claim\n"
                  "    // about x\n"
                  "    proves /* that */ (x == x) // of itself\n"
                  "{\n"
                  "    refl;\n"
                  "}\n");
}

// A comment between a clause's keyword and its '(' is no style violation where
// the formatter leaves it.
CPPL_TEST(check_style_accepts_a_comment_before_a_clauses_parenthesis) {
    CPPL_CHECK(style_diagnostics("verified int f(int x) // the input\n"
                                 "    expects /* why */ (x > 0) // positive\n"
                                 "    ensures // what\n"
                                 "        (result == x)\n"
                                 "{\n"
                                 "    return x;\n"
                                 "}\n")
                   .empty());
    CPPL_CHECK(has_style_message(style_diagnostics("verified int f(int x)\n"
                                                   "    ensures /* what */(result == x)\n"
                                                   "{\n"
                                                   "    return x;\n"
                                                   "}\n"),
                                 "requires one space"));
}

// A block comment between two arms moves whole too, as one between clauses.
CPPL_TEST(a_block_comment_between_arms_moves_whole) {
    const std::string formatted = formatted_once("enum class S { a, b };\n"
                                                 "proof p(S s) proves(true){\n"
                                                 "cases s {\n"
                                                 "  /* the first,\n"
                                                 "       which holds */\n"
                                                 "S::a=>{refl;}\n"
                                                 "               /* the second,\n"
                                                 "\n"
                                                 "                  which holds too */\n"
                                                 "S::b=>{refl;}\n"
                                                 "}}\n");
    CPPL_CHECK(formatted.find("    cases s {\n"
                              "        /* the first,\n"
                              "             which holds */\n"
                              "        S::a => {\n") != std::string::npos);
    CPPL_CHECK(formatted.find("        }\n"
                              "\n"
                              "        /* the second,\n"
                              "\n"
                              "           which holds too */\n"
                              "        S::b => {\n") != std::string::npos);
}

// Where a comment stands in a place this layer has no layout for, such as an
// arm's binder list, the construct is left as written: it is never laid out
// without the comment.
CPPL_TEST(a_comment_without_a_place_leaves_its_construct_as_written) {
    const std::string arms = "    induction n {\n"
                             "        zero=>{ refl; }\n"
                             "        successor(/* the one before */ pred)=>{ refl; }\n"
                             "    }\n";
    CPPL_CHECK_EQ(formatted_once("proof p(unsigned n) proves(n==n){\n" + arms + "}\n"),
                  "proof p(unsigned n)\n"
                  "    proves (n == n)\n"
                  "{\n" +
                      arms + "}\n");
}
