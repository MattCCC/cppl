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
                  "        : v(x)\n"
                  "    {}\n"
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

// SPEC: PROOF-012 PROOF-018
// Between any two words of a binding's header, one with a body, with evidence
// or with no annotation. A line comment ends its line: the '{' of a body
// begins the next one at the column of `let`, and any other word one level in.
CPPL_TEST(comments_in_a_bindings_header_stay_between_its_words) {
    CPPL_CHECK_EQ(formatted_once("proof p(unsigned x) proves(x==x){\n"
                                 "let/* a */h/* b */:/* c */x==x/* d */=/* e */same(x);\n"
                                 "  let i // f\n"
                                 "  = // g\n"
                                 "  same(x);\n"
                                 "      let j : x == x = // h\n"
                                 "  { let k:x==x // i\n"
                                 "=/* j */{refl;}\n"
                                 "let l:x==x=/* k */same( x );\n"
                                 "   let m = // l\n"
                                 "     same( x );\n"
                                 "exact k; }\n"
                                 "exact h;}\n"),
                  "proof p(unsigned x)\n"
                  "    proves (x == x)\n"
                  "{\n"
                  "    let /* a */ h /* b */ : /* c */ x==x /* d */ = /* e */ same(x);\n"
                  "    let i // f\n"
                  "        = // g\n"
                  "        same(x);\n"
                  "    let j : x == x = // h\n"
                  "    {\n"
                  "        let k : x==x // i\n"
                  "            = /* j */ {\n"
                  "            refl;\n"
                  "        }\n"
                  "        let l : x==x = /* k */ same(x);\n"
                  "        let m = // l\n"
                  "            same(x);\n"
                  "        exact k;\n"
                  "    }\n"
                  "    exact h;\n"
                  "}\n");
}

// SPEC: PROOF-008
// Between any two words of an assumption and before its `;`, at the top of a
// proof's body and in an arm. What follows a line comment begins the next line,
// one level in.
CPPL_TEST(comments_in_an_assumption_stay_between_its_words) {
    CPPL_CHECK_EQ(formatted_once("proof p(unsigned x) proves(x==x){\n"
                                 "assume/* a */h/* b */:/* c */x==0u/* d */;\n"
                                 "assume // e\n"
                                 "i // f\n"
                                 ": // g\n"
                                 "x==0u // h\n"
                                 "; // i\n"
                                 "induction x{zero=>{assume  /* j */  z  /* k */:x==0u  /* l */  ;refl;}\n"
                                 "successor(y)=>{assume s// m\n"
                                 ":y==y// n\n"
                                 ";refl;}}}\n"),
                  "proof p(unsigned x)\n"
                  "    proves (x == x)\n"
                  "{\n"
                  "    assume /* a */ h /* b */ : /* c */ x==0u /* d */;\n"
                  "    assume // e\n"
                  "        i // f\n"
                  "        : // g\n"
                  "        x==0u // h\n"
                  "        ; // i\n"
                  "    induction x {\n"
                  "        zero => {\n"
                  "            assume /* j */ z /* k */ : x==0u /* l */;\n"
                  "            refl;\n"
                  "        }\n"
                  "\n"
                  "        successor(y) => {\n"
                  "            assume s // m\n"
                  "                : y==y // n\n"
                  "                ;\n"
                  "            refl;\n"
                  "        }\n"
                  "    }\n"
                  "}\n");
}

// SPEC: PROOF-008
// After an assumption over two lines, too long for one, there is room for a
// comment on the second: it stays there whole.
CPPL_TEST(the_comment_after_an_assumption_over_two_lines_stays_whole) {
    const std::string first = "    assume h : " + std::string(80, 'a') + " &&\n";
    const std::string second = std::string(15, ' ') + std::string(70, 'b');
    const std::string head = "proof p(unsigned x)\n    proves (x == x)\n{\n";
    CPPL_CHECK_EQ(formatted_once(head + first + second + "   ;   // as it was given above\n    refl;\n}\n"),
                  head + first + second + "; // as it was given above\n    refl;\n}\n");
}

// The comments of two lines stand below each other, that of an assumption where
// its last line ends.
CPPL_TEST(a_comment_is_aligned_with_that_of_an_assumption_over_two_lines) {
    const std::string text = "proof p(unsigned x)\n"
                             "    proves (x == x)\n"
                             "{\n"
                             "    assume h : x == x &&\n"
                             "               x == x; // one\n"
                             "    refl;              // two\n"
                             "}\n";
    CPPL_CHECK_EQ(formatted_once(text), text);
}

// SPEC: CASE-004 CASE-006
// Before and after the arrow of an arm and between the words of an omission.
// Binders with a comment among them are used as written.
CPPL_TEST(comments_in_an_arms_header_stay_in_it) {
    CPPL_CHECK_EQ(formatted_once("proof p(unsigned n) proves(n==n){\n"
                                 "induction n {\n"
                                 "zero/* a */=>/* b */{refl;}\n"
                                 "successor /* c */ ( pred,/* d */step )=> // e\n"
                                 "{refl;}\n"
                                 "}\n"
                                 "}\n"
                                 "proof q(Flag f) proves(true){\n"
                                 "cases f {\n"
                                 "Flag::on // f\n"
                                 "=>{refl;}\n"
                                 "omit/* g */Flag::off/* h */by // i\n"
                                 "contradiction e;\n"
                                 "}\n"
                                 "}\n"),
                  "proof p(unsigned n)\n"
                  "    proves (n == n)\n"
                  "{\n"
                  "    induction n {\n"
                  "        zero /* a */ => /* b */ {\n"
                  "            refl;\n"
                  "        }\n"
                  "\n"
                  "        successor /* c */ ( pred,/* d */step ) => // e\n"
                  "        {\n"
                  "            refl;\n"
                  "        }\n"
                  "    }\n"
                  "}\n"
                  "proof q(Flag f)\n"
                  "    proves (true)\n"
                  "{\n"
                  "    cases f {\n"
                  "        Flag::on // f\n"
                  "            => {\n"
                  "            refl;\n"
                  "        }\n"
                  "\n"
                  "        omit /* g */ Flag::off /* h */ by // i\n"
                  "            contradiction e;\n"
                  "    }\n"
                  "}\n");
}

// SPEC: PROOF-012 CASE-004
// On the line of the '{' or of the '}' of a case analysis, of an arm and of a
// binding, at the top of a proof and inside an arm: each stays on that line,
// and what follows it begins the next one.
CPPL_TEST(comments_on_the_line_of_a_brace_stay_there) {
    CPPL_CHECK_EQ(formatted_once("proof p(bool a,bool b) proves(a==a){\n"
                                 "let h:a==a={ // a\n"
                                 "let i:a==a={/* b */refl;} // c\n"
                                 "exact i;}/* d */exact h;\n"
                                 "cases a{ // e\n"
                                 "true=>{ // f\n"
                                 "cases b{/* g */true=>{refl;}// h\n"
                                 "false=>{refl;}} // i\n"
                                 "/* j */}\n"
                                 "false=>{refl;/* k */}/* l */} // m\n"
                                 "}\n"),
                  "proof p(bool a, bool b)\n"
                  "    proves (a == a)\n"
                  "{\n"
                  "    let h : a==a = { // a\n"
                  "        let i : a==a = { /* b */\n"
                  "            refl;\n"
                  "        } // c\n"
                  "        exact i;\n"
                  "    } /* d */\n"
                  "    exact h;\n"
                  "    cases a { // e\n"
                  "        true => { // f\n"
                  "            cases b { /* g */\n"
                  "                true => {\n"
                  "                    refl;\n"
                  "                } // h\n"
                  "\n"
                  "                false => {\n"
                  "                    refl;\n"
                  "                }\n"
                  "            } // i\n"
                  "            /* j */\n"
                  "        }\n"
                  "\n"
                  "        false => {\n"
                  "            refl; /* k */\n"
                  "        } /* l */\n"
                  "    } // m\n"
                  "}\n");
}

// What follows a line comment there begins a line, a ';' too; behind a block
// comment the ';' stays where it is.
CPPL_TEST(what_follows_a_split_and_its_comment_begins_a_line) {
    CPPL_CHECK_EQ(formatted_once("verified int f(Flag f,bool b) ensures(result>=0){\n"
                                 "cases f{omit Flag::on by contradiction e;} // a\n"
                                 ";\n"
                                 "cases f{omit Flag::on by contradiction e;}/* b */;\n"
                                 "if(b) cases f{omit Flag::on by contradiction e;}/* c */else return 1;\n"
                                 "cases f{omit Flag::on by contradiction e;}/* d */return 0;\n"
                                 "}\n"),
                  "verified int f(Flag f, bool b)\n"
                  "    ensures (result >= 0)\n"
                  "{\n"
                  "    cases f {\n"
                  "        omit Flag::on by contradiction e;\n"
                  "    } // a\n"
                  "    ;\n"
                  "    cases f {\n"
                  "        omit Flag::on by contradiction e;\n"
                  "    } /* b */;\n"
                  "    if (b)\n"
                  "        cases f {\n"
                  "            omit Flag::on by contradiction e;\n"
                  "        } /* c */\n"
                  "    else\n"
                  "        return 1;\n"
                  "    cases f {\n"
                  "        omit Flag::on by contradiction e;\n"
                  "    } /* d */\n"
                  "    return 0;\n"
                  "}\n");
}

// The lines a block comment goes on over move with it. A string literal's stay
// where they are, for their whitespace is its value, and so does a comment
// after them.
CPPL_TEST(a_block_comment_in_an_arm_moves_whole_and_a_literal_does_not) {
    CPPL_CHECK_EQ(formatted_once("proof p(bool a) proves(a==a){\n"
                                 "    cases a {\n"
                                 "        true => {\n"
                                 "  refl; /* by\n"
                                 "           computation,\n"
                                 "\n"
                                 "    at once */\n"
                                 "        }\n"
                                 "\n"
                                 "        false => {\n"
                                 "  exact h(R\"(a\n"
                                 "  b)\"); /* as\n"
                                 "           written */\n"
                                 "        }\n"
                                 "    }\n"
                                 "}\n"),
                  "proof p(bool a)\n"
                  "    proves (a == a)\n"
                  "{\n"
                  "    cases a {\n"
                  "        true => {\n"
                  "            refl; /* by\n"
                  "                     computation,\n"
                  "\n"
                  "              at once */\n"
                  "        }\n"
                  "\n"
                  "        false => {\n"
                  "            exact h(R\"(a\n"
                  "  b)\"); /* as\n"
                  "           written */\n"
                  "        }\n"
                  "    }\n"
                  "}\n");
}

// On a line it shares, too: after the declarator and the ')' of a clause, after
// the '{' and the '}' of an arm, a split and a binding and after a statement,
// the lines a block comment goes on over stay below its first word.
CPPL_TEST(the_lines_of_a_comment_that_shares_a_line_move_with_it) {
    CPPL_CHECK_EQ(formatted_once("verified int f(int n)   /* a\n"
                                 "                           b */ expects(n>0) /* c\n"
                                 "                                                d */ {return n;}\n"
                                 "proof p(bool a) proves(a==a){\n"
                                 "cases a{ /* e\n"
                                 "            f */\n"
                                 "true=>{ /* g\n"
                                 "           h */refl; /* i\n"
                                 "                        j */ } /* k\n"
                                 "                                  l */ false=>{\n"
                                 "        let h:a==a={ /* m\n"
                                 "                        n */ refl;} /* o\n"
                                 "                                       p */ exact h;}}\n"
                                 "}\n"),
                  "verified int f(int n) /* a\n"
                  "                         b */\n"
                  "    expects (n > 0) /* c\n"
                  "                       d */\n"
                  "{\n"
                  "    return n;\n"
                  "}\n"
                  "proof p(bool a)\n"
                  "    proves (a == a)\n"
                  "{\n"
                  "    cases a { /* e\n"
                  "                 f */\n"
                  "        true => { /* g\n"
                  "                     h */\n"
                  "            refl; /* i\n"
                  "                     j */\n"
                  "        } /* k\n"
                  "             l */\n"
                  "\n"
                  "        false => {\n"
                  "            let h : a==a = { /* m\n"
                  "                                n */\n"
                  "                refl;\n"
                  "            } /* o\n"
                  "                 p */\n"
                  "            exact h;\n"
                  "        }\n"
                  "    }\n"
                  "}\n");
}

// Inside a clause's predicate, too: the clause moves, the spaces before the
// comment go, and a second run moves nothing any more. So it is where the
// clause's '(' stands on a line of its own below a line comment. clang-format
// leaves an expression alone that such a comment ends.
CPPL_TEST(the_lines_of_a_comment_in_a_predicate_move_with_it) {
    CPPL_CHECK_EQ(formatted_once("verified int f(int n) expects(n>0/* a\n"
                                 "                                    b\n"
                                 "\n"
                                 "                                  c */&&n<9) ensures(result==n){\n"
                                 "        while(n>0) invariant(n>0||/* d\n"
                                 "                                      e */n<1){--n;}\n"
                                 "return n;}\n"
                                 "law g(int n) proves // f\n"
                                 "(n==n /* g\n"
                                 "         h */);\n"
                                 "law h(int n) proves(f(/* i\n"
                                 "              j */ n,n)==n);\n"),
                  "verified int f(int n)\n"
                  "    expects (n > 0 /* a\n"
                  "                      b\n"
                  "\n"
                  "                    c */\n"
                  "             && n < 9)\n"
                  "    ensures (result == n)\n"
                  "{\n"
                  "    while (n > 0)\n"
                  "        invariant (n > 0 || /* d\n"
                  "                                e */\n"
                  "                   n < 1)\n"
                  "    {\n"
                  "        --n;\n"
                  "    }\n"
                  "    return n;\n"
                  "}\n"
                  "law g(int n)\n"
                  "    proves // f\n"
                  "        (n==n /* g\n"
                  "                 h */);\n"
                  "law h(int n)\n"
                  "    proves (f(/* i\n"
                  "      j */ n, n) == n);\n");
}

// Between `where` and the predicate's parenthesis, and inside it.
CPPL_TEST(comments_around_a_refinements_predicate_are_kept) {
    CPPL_CHECK_EQ(formatted_once("type A=int where/* a */(self>0);\n"
                                 "type B=int where(self>0/* b */);\n"
                                 "type C=int where // c\n"
                                 "(self>0);\n"),
                  "type A = int where /* a */ (self > 0);\n"
                  "type B = int where (self > 0 /* b */);\n"
                  "type C = int where // c\n"
                  "    (self > 0);\n");
}

// Where anything stands in a place this layer has no layout for, such as a
// form feed among an arm's binders, the construct is left as written: it is
// never laid out without it.
CPPL_TEST(a_byte_without_a_place_leaves_its_construct_as_written) {
    const std::string arms = "    induction n {\n"
                             "        zero=>{ refl; }\n"
                             "        successor(\fpred)=>{ refl; }\n"
                             "    }\n";
    CPPL_CHECK_EQ(formatted_once("proof p(unsigned n) proves(n==n){\n" + arms + "}\n"), "proof p(unsigned n)\n"
                                                                                        "    proves (n == n)\n"
                                                                                        "{\n" +
                                                                                            arms + "}\n");
}
