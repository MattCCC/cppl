// Formatter tests (formatter_test): proof declarations and proof arms, and
// contextual words that stay ordinary C++.

#include "cppl/formatter/format.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <string>
#include <vector>

using namespace formatter_test_detail;

using namespace cppl;

// -----------------------------------------------------------------------------
// Proof declarations and proof arms
// -----------------------------------------------------------------------------

CPPL_TEST(proof_proves_clause_moves_to_its_own_line) {
    const std::string input = "proof p() proves(1==1){refl;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("proof p()\n    proves (1 == 1)\n{\n") != std::string::npos);
}

CPPL_TEST(already_canonical_proof_header_is_a_no_op) {
    const std::string input = "proof p()\n    proves (1 == 1)\n{\n    refl;\n}\n";
    const formatter::FormatResult result = document_result(input);
    CPPL_CHECK(result.ok);
    CPPL_CHECK(result.edits.empty());
}

CPPL_TEST(cases_arms_are_expanded_and_separated_by_one_blank_line) {
    const std::string input = "enum class Flag { on, off };\n"
                              "proof p(Flag f) proves(f==Flag::on||f==Flag::off){\n"
                              "cases f { Flag::on=>{refl;} Flag::off=>{refl;} }\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("Flag::on => {\n") != std::string::npos);
    CPPL_CHECK(formatted.find("}\n\n        Flag::off => {") != std::string::npos);
}

// SPEC: CASE-017
// A split in a verified body lays its arms out as a proof body's does, and the
// statement after it keeps a line of its own at the split's indentation.
CPPL_TEST(a_split_on_a_runtime_path_lays_out_its_arms_and_keeps_the_next_statement_apart) {
    const std::string input = "enum class Flag { on, off };\n"
                              "verified int f(Flag f) ensures(result==0){\n"
                              "cases f { Flag::on=>{} Flag::off=>{} unnamed(v)=>{} } return 0;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("    cases f {\n        Flag::on => {\n        }\n\n        Flag::off => {") !=
               std::string::npos);
    CPPL_CHECK(formatted.find("        unnamed(v) => {\n        }\n    }\n    return 0;\n}") != std::string::npos);
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

// SPEC: CASE-017
// As the unbraced body of an `if`, a split is indented as any other statement
// there, and the statement after it returns to the `if`'s own level.
CPPL_TEST(a_split_as_an_unbraced_if_body_is_indented_as_its_body) {
    const std::string input = "enum class Flag { on, off };\n"
                              "verified int f(Flag f, bool b) ensures(result==0){\n"
                              "if (b)\n"
                              "cases f { Flag::on=>{} Flag::off=>{} unnamed(v)=>{} } return 0;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("    if (b)\n        cases f {\n            Flag::on => {\n") != std::string::npos);
    CPPL_CHECK(formatted.find("            }\n        }\n    return 0;\n}") != std::string::npos);
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

// SPEC: CASE-017
// Below an `if` inside another one, below `else`, under a label and in a
// lambda a split begins a line where any other statement would, and so does
// what follows it: the block after an unbraced split is not its body.
CPPL_TEST(a_split_and_what_follows_it_stand_where_any_statement_would) {
    const std::string split = "cases f{omit Flag::on by contradiction e;}";
    CPPL_CHECK_EQ(formatted_once("verified int f(Flag f,int n) ensures(result==0){\n"
                                 "if(n>1)if(n>2)" +
                                 split +
                                 "\nif(n>3){n=1;}\n"
                                 "if(n>4)n=2;else " +
                                 split +
                                 "n=3;\n"
                                 "switch(n){case 1:" +
                                 split +
                                 "break;}\n"
                                 "run([&]{" +
                                 split + "});return 0;}\n"),
                  "verified int f(Flag f, int n)\n"
                  "    ensures (result == 0)\n"
                  "{\n"
                  "    if (n > 1)\n"
                  "        if (n > 2)\n"
                  "            cases f {\n"
                  "                omit Flag::on by contradiction e;\n"
                  "            }\n"
                  "    if (n > 3) {\n"
                  "        n = 1;\n"
                  "    }\n"
                  "    if (n > 4)\n"
                  "        n = 2;\n"
                  "    else\n"
                  "        cases f {\n"
                  "            omit Flag::on by contradiction e;\n"
                  "        }\n"
                  "    n = 3;\n"
                  "    switch (n) {\n"
                  "        case 1:\n"
                  "            cases f {\n"
                  "                omit Flag::on by contradiction e;\n"
                  "            }\n"
                  "            break;\n"
                  "    }\n"
                  "    run([&] {\n"
                  "        cases f {\n"
                  "            omit Flag::on by contradiction e;\n"
                  "        }\n"
                  "    });\n"
                  "    return 0;\n"
                  "}\n");
}

// SPEC: CASE-017 PROOF-012
// Behind the '{' of its body or another statement on the line a split and a
// binding begin a line, and one blank line before or after them stays, as
// around any other statement.
CPPL_TEST(a_split_and_a_binding_begin_a_line) {
    CPPL_CHECK_EQ(formatted_once("proof p(unsigned n) proves(n==n){let h:n==n={refl;}\n"
                                 "\n"
                                 "\n"
                                 "\n"
                                 "let i=same(n);let j:n==n={refl;}induction n{zero=>{refl;}}\n"
                                 "\n"
                                 "exact h;}\n"),
                  "proof p(unsigned n)\n"
                  "    proves (n == n)\n"
                  "{\n"
                  "    let h : n==n = {\n"
                  "        refl;\n"
                  "    }\n"
                  "\n"
                  "    let i = same(n);\n"
                  "    let j : n==n = {\n"
                  "        refl;\n"
                  "    }\n"
                  "    induction n {\n"
                  "        zero => {\n"
                  "            refl;\n"
                  "        }\n"
                  "    }\n"
                  "\n"
                  "    exact h;\n"
                  "}\n");
}

// SPEC: PROOF-012
// The right-hand side of a binding is laid out as an assignment's: a product
// is no declaration, and what does not fit on the line begins the next one.
// Around a comment in the header, too.
CPPL_TEST(a_bindings_right_hand_side_is_laid_out_as_an_assignments) {
    const std::string number = "a_number_with_a_rather_long_name";
    CPPL_CHECK_EQ(formatted_once("proof p(@Z a,@Z b,unsigned " + number +
                                 ") proves(true){\n"
                                 "let c:@Z=a*b;\n"
                                 "let h:" +
                                 number + "==" + number + "=same(" + number +
                                 ",a*b+c);\n"
                                 "let i/* i */:" +
                                 number + "==" + number + "=same(" + number +
                                 ",a*b);\n"
                                 "let j:" +
                                 number + "==" + number +
                                 " // what it says\n"
                                 "=same(" +
                                 number +
                                 ",a*b);\n"
                                 "exact h;}\n"),
                  "proof p(@Z a, @Z b, unsigned " + number +
                      ")\n"
                      "    proves (true)\n"
                      "{\n"
                      "    let c : @Z = a * b;\n"
                      "    let h : " +
                      number + "==" + number +
                      " =\n"
                      "        same(" +
                      number +
                      ", a * b + c);\n"
                      "    let i /* i */ : " +
                      number + "==" + number +
                      " =\n"
                      "        same(" +
                      number +
                      ", a * b);\n"
                      "    let j : " +
                      number + "==" + number +
                      " // what it says\n"
                      "        = same(" +
                      number +
                      ", a * b);\n"
                      "    exact h;\n"
                      "}\n");
}

// SPEC: CASE-006 PROOF-012
// A statement of an arm or of a binding's body is laid out as one at the top of
// a proof's body is: a right-hand side its line has no room for begins the
// next one, a call is broken only where it does not fit, and operators get
// their spaces, those of C++L whole. What an assumption states is kept as
// written.
CPPL_TEST(a_statement_in_an_arm_is_laid_out_as_one_of_a_proofs_body) {
    CPPL_CHECK_EQ(
        formatted_once(
            "proof q(bool b,unsigned n) proves(n==n){\n"
            "cases b{true=>{\n"
            "let bound:n==n\n"
            "=same_number(first_number,second_number*second_number+second_number+second_number+1u);\n"
            "exact  again( bound,\n"
            "n*n );}\n"
            "false=>{let inner:n==n={rewrite  again( bound , n*n );\n"
            "exact again(inner_bound,second_number*second_number+second_number,second_number*second_number+1u,n);}\n"
            "assume h : forall(unsigned k){k==k}==>  b;\n"
            "rewrite again(match(c){Red=>Blue},b==>b);\n"
            "exact  inner ;}}\n"
            "}\n"),
        "proof q(bool b, unsigned n)\n"
        "    proves (n == n)\n"
        "{\n"
        "    cases b {\n"
        "        true => {\n"
        "            let bound : n==n =\n"
        "                same_number(first_number, second_number * second_number + second_number + second_number + "
        "1u);\n"
        "            exact again(bound, n * n);\n"
        "        }\n"
        "\n"
        "        false => {\n"
        "            let inner : n==n = {\n"
        "                rewrite again(bound, n * n);\n"
        "                exact again(inner_bound, second_number * second_number + second_number,\n"
        "                            second_number * second_number + 1u, n);\n"
        "            }\n"
        "            assume h : forall(unsigned k){k==k}==>  b;\n"
        "            rewrite again(match(c){Red => Blue}, b ==> b);\n"
        "            exact inner;\n"
        "        }\n"
        "    }\n"
        "}\n");
}

// SPEC: CASE-006
// An induction without arms has a subject and no block, and in an arm it is
// laid out as at the top of a proof's body.
CPPL_TEST(an_induction_without_arms_is_laid_out_in_an_arm_too) {
    CPPL_CHECK_EQ(formatted_once("proof p(bool b,unsigned x) proves(x==x){\n"
                                 "cases b{true=>{induction   x  ;}\n"
                                 "false=>{refl;}}\n"
                                 "induction   x  ;\n"
                                 "}\n"),
                  "proof p(bool b, unsigned x)\n"
                  "    proves (x == x)\n"
                  "{\n"
                  "    cases b {\n"
                  "        true => {\n"
                  "            induction x;\n"
                  "        }\n"
                  "\n"
                  "        false => {\n"
                  "            refl;\n"
                  "        }\n"
                  "    }\n"
                  "    induction x;\n"
                  "}\n");
}

// A string literal is never parted: clang-format would write one its line has
// no room for as two, and this layer adds no byte.
CPPL_TEST(a_long_string_literal_in_an_arm_stays_whole) {
    const std::string literal = '"' + std::string(120, 'a') + " b\"";
    CPPL_CHECK_EQ(formatted_once("proof p(unsigned n) proves(n==n){\n"
                                 "induction n{zero=>{exact named(n*n," +
                                 literal +
                                 ");}\n"
                                 "successor(m)=>{exact h;}}\n"
                                 "}\n"),
                  "proof p(unsigned n)\n"
                  "    proves (n == n)\n"
                  "{\n"
                  "    induction n {\n"
                  "        zero => {\n"
                  "            exact named(\n"
                  "                n * n,\n"
                  "                " +
                      literal +
                      ");\n"
                      "        }\n"
                      "\n"
                      "        successor(m) => {\n"
                      "            exact h;\n"
                      "        }\n"
                      "    }\n"
                      "}\n");
}

#ifdef CPPL_TEST_FIXTURES_DIR
// SPEC: CASE-017
// A case split or an induction written with the '{' of its arms below its
// subject, at another indentation, after another split or with a word on a
// line each keeps every letter. Its header is one edit, and its lines are
// withheld from clang-format, which would indent or join them in an edit that
// overlaps it.
CPPL_TEST(a_split_out_of_layout_keeps_its_keyword_and_gets_its_header_on_one_line) {
    const std::string formatted = formatted_once(unformatted_fixture("split_keyword"));
    CPPL_CHECK_EQ(count_occurrences(formatted, "\n{\n    cases f {\n        Flag::on => {\n        }\n"), 4U);
    CPPL_CHECK(formatted.find("\n    }\n    cases g {\n        Flag::on => {\n") != std::string::npos);
    CPPL_CHECK(formatted.find("\n{\n    induction n {\n        zero => {\n            refl;\n") != std::string::npos);
}

// SPEC: CASE-017
// A '{' joined to the line of a line comment would be part of the comment and
// open no block: after one it begins the next line, at the keyword's column. A
// block comment ends on its line, so the '{' follows it there.
CPPL_TEST(the_brace_of_a_split_begins_a_line_after_a_line_comment_in_its_header) {
    const std::string formatted = formatted_once(unformatted_fixture("split_keyword"));
    CPPL_CHECK(formatted.find("\n{\n    cases f // which way the flag points\n    {\n        Flag::on => {\n") !=
               std::string::npos);
    CPPL_CHECK(formatted.find("\n{\n    cases f /* which way */ {\n        Flag::on => {\n") != std::string::npos);
}

// SPEC: CASE-017
// A split or an induction inside an arm or a binding's body has its header
// laid out as one at the top of a body is: keyword, subject and '{' on one
// line, and the '{' on the next line after a line comment, which would
// otherwise take the brace into the comment and leave the arms without a
// block.
CPPL_TEST(a_nested_split_keeps_its_brace_off_a_line_comment_in_its_header) {
    const std::string formatted = formatted_once(unformatted_fixture("nested_header"));
    CPPL_CHECK(formatted.find("        true => {\n"
                              "            cases b // the second one\n"
                              "            {\n"
                              "                true => {\n") != std::string::npos);
    CPPL_CHECK(formatted.find("            cases b /* the second one */ {\n                true => {\n") !=
               std::string::npos);
    CPPL_CHECK(formatted.find("    let h : n == n = {\n"
                              "        induction n // by its size\n"
                              "        {\n"
                              "            zero => {\n") != std::string::npos);
    CPPL_CHECK(formatted.find("        true => {\n            cases b {\n                true => {\n") !=
               std::string::npos);
    CPPL_CHECK(formatted.find("        Flag::on => {\n"
                              "            cases g // the second flag\n"
                              "            {\n"
                              "                Flag::on => {\n") != std::string::npos);
}

// SPEC: CASE-006 PROOF-012
// A line break inside a string literal, a raw one or one continued with a
// backslash, is part of its value, and so is the whitespace after it. The
// statement holding the literal is indented with its arm or its binding's
// body; the lines the literal continues on are copied as written, a blank one
// among them.
CPPL_TEST(a_string_literal_holding_a_line_break_is_copied_as_written_in_an_arm) {
    const std::string formatted = formatted_once(unformatted_fixture("arm_strings"));
    CPPL_CHECK(formatted.find("        true => {\n"
                              "            assume h : n == 4ul;\n"
                              "            exact stays(n, sizeof(R\"(a\n"
                              "b)\"));\n"
                              "        }\n") != std::string::npos);
    CPPL_CHECK(formatted.find("            exact stays(n, sizeof(R\"(a\n"
                              "\n"
                              "   b\n"
                              " )\"));\n"
                              "        }\n") != std::string::npos);
    CPPL_CHECK(formatted.find("\n{\n"
                              "    let all : n == 4ul ==> n == sizeof(R\"(a\n"
                              "b)\") = {\n"
                              "        assume h : n == 4ul;\n"
                              "        exact stays(n, sizeof(R\"(a\n"
                              "b)\"));\n"
                              "    }\n"
                              "    exact all;\n") != std::string::npos);
    CPPL_CHECK(formatted.find("        true => {\n"
                              "            let all : n == 4ul ==> n == sizeof(R\"(a\n"
                              "b)\") = {\n"
                              "                assume h : n == 4ul;\n"
                              "                exact stays(n, sizeof(R\"(a\n"
                              "b)\"));\n"
                              "            }\n"
                              "            exact all;\n") != std::string::npos);
    CPPL_CHECK(formatted.find("            exact stays(n, sizeof(\"a\\\n"
                              "   b\"));\n"
                              "        }\n") != std::string::npos);
}
#endif

// SPEC: CASE-017
// A range that reaches the line of a split's keyword alone lays the header
// out, the brace written below it included, and leaves the arms as written.
CPPL_TEST(formatting_the_line_of_a_split_keyword_lays_out_its_header) {
    const std::string input = "enum class Flag { on, off };\n"
                              "verified int f(Flag f)\n"
                              "    ensures (result == 0)\n"
                              "{\n"
                              "  cases f\n"
                              "  {\n"
                              "    Flag::on => {}\n"
                              "    Flag::off => {}\n"
                              "    unnamed(v) => {}\n"
                              "  }\n"
                              "    return 0;\n"
                              "}\n";
    const std::string formatted = format_ranges_text(input, {source::ByteSpan{input.find("cases f"), 1}});
    CPPL_CHECK_EQ(without_whitespace(formatted), without_whitespace(input));
    CPPL_CHECK(formatted.find("\n{\n    cases f {\n    Flag::on => {}\n") != std::string::npos);
}

CPPL_TEST(proof_arm_binders_have_no_space_before_binding_parenthesis) {
    const std::string input = "proof p(unsigned n) proves(n==n){\n"
                              "induction n { zero=>{refl;} successor(pred)=>{refl;} }\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("successor(pred) => {") != std::string::npos);
    CPPL_CHECK(formatted.find("successor (pred)") == std::string::npos);
}

CPPL_TEST(nested_cases_keep_each_arm_expanded) {
    const std::string input =
        "enum class Flag { on, off };\n"
        "proof p(Flag a,Flag b) proves(a==a){\n"
        "cases a { Flag::on=>{cases b { Flag::on=>{refl;} Flag::off=>{refl;} }} Flag::off=>{refl;} }\n"
        "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(count_occurrences(formatted, "Flag::on => {") >= 2);
    CPPL_CHECK(formatted.find("\n\n") != std::string::npos);
}

CPPL_TEST(induction_arms_use_the_same_canonical_arm_layout) {
    const std::string input =
        "proof p(unsigned n) proves(n==n){induction n { zero=>{refl;} successor(pred)=>{refl;} }}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("zero => {\n") != std::string::npos);
    CPPL_CHECK(formatted.find("\n\n        successor(pred) => {\n") != std::string::npos);
}

CPPL_TEST(decompose_arm_uses_canonical_bindings_arrow_and_brace) {
    const std::string input =
        "#include <utility>\n"
        "proof p(std::pair<int, int> x) proves(true){decompose x { components(first,second)=>{refl;} }}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("components(first, second) => {") != std::string::npos);
}

CPPL_TEST(variant_alternative_arm_keeps_template_index_attached_to_label) {
    const std::string input =
        "#include <variant>\n"
        "proof p(std::variant<int> x) proves(true){cases x { alternative<0>(value)=>{refl;} valueless=>{refl;} }}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("alternative<0>(value) => {") != std::string::npos);
}

CPPL_TEST(valueless_residual_arm_has_no_invented_binder_parentheses) {
    const std::string input = "#include <variant>\n"
                              "proof p(std::variant<int> x) proves(true){cases x { valueless=>{refl;} }}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("valueless => {") != std::string::npos);
    CPPL_CHECK(formatted.find("valueless()") == std::string::npos);
}

CPPL_TEST(unnamed_enum_residual_arm_uses_binder_form) {
    const std::string input = "enum class E { known };\n"
                              "proof p(E e) proves(true){cases e { unnamed(value)=>{refl;} }}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("unnamed(value) => {") != std::string::npos);
}

CPPL_TEST(primitive_proof_commands_remain_statements_not_call_syntax) {
    const std::string input = "proof p(int x) proves(x==x){refl;rewrite eq;exact h;apply lemma;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("refl;") != std::string::npos);
    CPPL_CHECK(formatted.find("rewrite eq;") != std::string::npos);
    CPPL_CHECK(formatted.find("exact h;") != std::string::npos);
    CPPL_CHECK(formatted.find("apply lemma;") != std::string::npos);
    CPPL_CHECK(formatted.find("refl()") == std::string::npos);
}

CPPL_TEST(proof_comments_are_preserved) {
    const std::string input = "proof p() proves(1==1){// closes by reflexivity\nrefl;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("// closes by reflexivity") != std::string::npos);
}

CPPL_TEST(comments_between_proof_arms_are_preserved) {
    // A comment beside an arm, rather than inside one, belongs to no arm's
    // body. Rebuilding the arm block from its arms alone used to drop it
    // silently, which is data loss, and a comment explaining why a case is
    // omitted is exactly what an author writes above `omit`.
    const std::string input = "enum class S { a, b };\n"
                              "proof p(S s) proves(true){cases s { // the partition\n"
                              "// first\n"
                              "S::a=>{refl;} // after a\n"
                              "\n"
                              "   // why b cannot occur\n"
                              "omit S::b by contradiction h; // see the premise\n"
                              "/* the rest */ unnamed(v)=>{refl;}\n"
                              "// trailing\n"
                              "}}\n";
    const std::string once = format_text(input);
    CPPL_CHECK(once.find("cases s { // the partition\n") != std::string::npos);
    CPPL_CHECK(once.find("        // first\n        S::a => {\n") != std::string::npos);
    CPPL_CHECK(once.find("        } // after a\n") != std::string::npos);
    CPPL_CHECK(once.find("\n\n        // why b cannot occur\n        omit S::b by contradiction h;") !=
               std::string::npos);
    CPPL_CHECK(once.find("omit S::b by contradiction h; // see the premise\n") != std::string::npos);
    CPPL_CHECK(once.find("\n\n        /* the rest */\n        unnamed(v) => {\n") != std::string::npos);
    CPPL_CHECK(once.find("        }\n\n        // trailing\n    }\n") != std::string::npos);
    // Laying the comments out is a fixed point, like the rest of the block.
    CPPL_CHECK_EQ(format_text(once), once);
}

CPPL_TEST(proof_arm_formatting_is_idempotent) {
    const std::string input = "enum class Flag { on, off };\n"
                              "proof p(Flag f) proves(true){cases f { Flag::on=>{refl;} Flag::off=>{refl;} }}\n";
    const std::string once = format_text(input);
    const std::string twice = format_text(once);
    CPPL_CHECK_EQ(once, twice);
}

CPPL_TEST(class_scope_proof_header_and_body_indent_relative_to_class) {
    const std::string input = "struct S {\nproof p() proves(1==1){refl;}\n};\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("    proof p()\n        proves (1 == 1)\n    {\n") != std::string::npos);
}

// -----------------------------------------------------------------------------
// Contextual-word safety / C++ superset behavior
// -----------------------------------------------------------------------------

CPPL_TEST(contextual_words_remain_valid_ordinary_cpp_identifiers) {
    const std::string input = "int law=1; int proof=2; int proves=3; int pure=4; int verified=5;\n"
                              "int ghost=6; int unsafe=7; int trusted=8; int type=9; int where=10;\n"
                              "int expects=11; int ensures=12; int decreases=13; int invariant=14;\n"
                              "int forall=15; int exists=16;\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("int law = 1;") != std::string::npos);
    CPPL_CHECK(formatted.find("int expects = 11;") != std::string::npos);
    CPPL_CHECK(formatted.find("int invariant = 14;") != std::string::npos);
}

CPPL_TEST(ordinary_cpp_functions_named_expects_ensures_and_proves_are_not_clause_syntax) {
    const std::string input =
        "int expects(int x){return x;} int ensures(int x){return x;} int proves(int x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("int expects(int x) {") != std::string::npos);
    CPPL_CHECK(formatted.find("int ensures(int x) {") != std::string::npos);
    CPPL_CHECK(formatted.find("int proves(int x) {") != std::string::npos);
}

CPPL_TEST(ordinary_cpp_type_named_ghost_is_not_cppl_ghost_declaration) {
    const std::string input = "struct ghost{int value;};\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("struct ghost {") != std::string::npos);
}

CPPL_TEST(member_named_result_outside_postcondition_remains_ordinary_cpp) {
    const std::string input = "struct S{int result;};\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("int result;") != std::string::npos);
}

CPPL_TEST(function_named_old_outside_postcondition_remains_ordinary_cpp) {
    const std::string input = "int old(int x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("int old(int x) {") != std::string::npos);
}
