// Formatter tests (formatter_test): the four `let` forms of GRAMMAR.md 5 and
// the member and index notation of mathematical units. A binding's header is
// `let h : P = ` or `let h = `, its annotation kept as written, its right-hand
// side laid out as C++; formatting changes whitespace only, keeps every
// comment and is idempotent.

#include "cppl/formatter/format.hpp"
#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <string>

using namespace formatter_test_detail;

using namespace cppl;

CPPL_TEST(a_binding_with_a_written_proposition_gets_a_canonical_header) {
    const std::string formatted = formatted_once("law refl_le(unsigned x) proves(x<=x);\n"
                                                 "proof p(unsigned x) proves(x<=x){\n"
                                                 "      let a:x<=x=refl_le( x );\n"
                                                 "exact a;}\n");
    CPPL_CHECK(formatted.find("{\n    let a : x<=x = refl_le(x);\n    exact a;\n}\n") != std::string::npos);
}

CPPL_TEST(a_binding_of_an_inferred_proposition_has_no_annotation) {
    const std::string formatted = formatted_once("law refl_le(unsigned x) proves(x<=x);\n"
                                                 "proof p(unsigned x) proves(x<=x){\n"
                                                 "  let a=refl_le(x);\n"
                                                 "  exact a;\n"
                                                 "}\n");
    CPPL_CHECK(formatted.find("\n    let a = refl_le(x);\n") != std::string::npos);
    CPPL_CHECK(formatted.find("let a :") == std::string::npos);
}

CPPL_TEST(a_value_binding_keeps_its_type_as_written) {
    const std::string formatted = formatted_once("law twice(@Fn<@Z,@Z> f, @Z a) proves(f(a)==f(a)){\n"
                                                 "   let t:@Z=a+a;\n"
                                                 "  let g:@Fn<@Z,@Z> =f;\n"
                                                 "}\n");
    CPPL_CHECK(formatted.find("\n    let t : @Z = a + a;\n") != std::string::npos);
    CPPL_CHECK(formatted.find("\n    let g : @Fn<@Z,@Z> = f;\n") != std::string::npos);
}

// The proposition of a binding is C++L, never respaced as C++, connectives
// included; only the header's own separators are laid out.
CPPL_TEST(a_binding_proposition_with_connectives_is_kept_byte_for_byte) {
    const std::string formatted = formatted_once("proof p(unsigned x) proves(x==x){\n"
                                                 "  let w:(x==x ==> x==x)=lemma(x);\n"
                                                 "  let e : x==x <==> x==x=same(x);\n"
                                                 "  refl;\n"
                                                 "}\n");
    CPPL_CHECK(formatted.find("\n    let w : (x==x ==> x==x) = lemma(x);\n") != std::string::npos);
    CPPL_CHECK(formatted.find("\n    let e : x==x <==> x==x = same(x);\n") != std::string::npos);
}

CPPL_TEST(bindings_in_a_mathematical_law_body_use_every_form) {
    const std::string formatted = formatted_once("law absorb(@Type T, @Fn<T,T,T> meet, @Fn<T,T,T> join, T a)\n"
                                                 "    expects (m : forall(T x, T y){meet(x, join(x,y)) == x},\n"
                                                 "        j : forall(T x, T y){join(x, meet(x,y)) == x})\n"
                                                 "    proves (meet(a, a) == a)\n"
                                                 "{\n"
                                                 "  let s1=j(a,a);\n"
                                                 "      let s2:meet(a, join(a, meet(a,a))) == a=m(a,meet(a,a));\n"
                                                 "  let b:@Z=@Z(2);\n"
                                                 "  let s3:meet(a,a)==a={ exact s2; }\n"
                                                 "}\n");
    CPPL_CHECK(formatted.find("{\n    let s1 = j(a, a);\n"
                              "    let s2 : meet(a, join(a, meet(a,a))) == a = m(a, meet(a, a));\n"
                              "    let b : @Z = @Z(2);\n"
                              "    let s3 : meet(a,a)==a = {\n"
                              "        exact s2;\n"
                              "    }\n"
                              "}\n") != std::string::npos);
}

// Inside a binding's body and inside an arm a binding gets the same header,
// and a trailing comment stays on its line; a further statement on that line
// begins a line of its own. The statement holding the arms is indented as
// every statement of the body is.
CPPL_TEST(nested_bindings_get_the_same_header_and_keep_their_line) {
    const std::string formatted = formatted_once("proof q(unsigned x) proves(x==x){\n"
                                                 "  let outer:x==x={\n"
                                                 "      let inner:x==x=k(x);   // first\n"
                                                 "   let again=k(x);\n"
                                                 "   exact again;\n"
                                                 "  }\n"
                                                 "  induction x {\n"
                                                 "    zero=>{ let z:x==x=k(x);\n"
                                                 "      exact z; }\n"
                                                 "    successor(pred)=>{ let y = k(x); exact y; }\n"
                                                 "  }\n"
                                                 "}\n");
    CPPL_CHECK(formatted.find("    let outer : x==x = {\n"
                              "        let inner : x==x = k(x);   // first\n"
                              "        let again = k(x);\n"
                              "        exact again;\n"
                              "    }\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    }\n"
                              "    induction x {\n"
                              "        zero => {\n"
                              "            let z : x==x = k(x);\n"
                              "            exact z;\n"
                              "        }\n") != std::string::npos);
    CPPL_CHECK(formatted.find("            let y = k(x);\n"
                              "            exact y;\n") != std::string::npos);
}

#ifdef CPPL_TEST_FIXTURES_DIR
// SPEC: PROOF-012
// A binding whose name, annotation and `=` stand on lines of their own keeps
// the '{' of its body: the lines of its header are withheld from clang-format,
// which would join them in an edit that overlaps the header's and so takes the
// brace with it. The header is `let h : P = {` on one line wherever it stands:
// in a proof, in another binding's body and in an arm.
CPPL_TEST(a_binding_with_its_header_on_several_lines_keeps_the_brace_of_its_body) {
    const std::string formatted = formatted_once(unformatted_fixture("let_header"));
    CPPL_CHECK_EQ(count_occurrences(formatted, "\n{\n    let h : x == x = {\n        refl;\n    }\n    exact h;\n}\n"),
                  3U);
    CPPL_CHECK(formatted.find("\n{\n    let h : x == x = same(x);\n    exact h;\n}\n") != std::string::npos);
    CPPL_CHECK(formatted.find("\n{\n    let outer : x == x = {\n"
                              "        let inner : x == x = {\n"
                              "            refl;\n"
                              "        }\n"
                              "        exact inner;\n"
                              "    }\n"
                              "    exact outer;\n"
                              "}\n") != std::string::npos);
    CPPL_CHECK(formatted.find("        zero => {\n"
                              "            let h : x == x = {\n"
                              "                refl;\n"
                              "            }\n"
                              "            refl;\n"
                              "        }\n") != std::string::npos);
}
#endif

// Statements written on one line inside an arm or a binding's body each begin
// a line of their own; a comment keeps its place, and only whitespace changes.
CPPL_TEST(statements_on_one_line_in_an_arm_get_a_line_each) {
    const std::string input = "proof q(unsigned x) proves(x==x){\n"
                              "  let outer:x==x={ assume h : x==x;   exact h; }\n"
                              "  induction x {\n"
                              "    zero=>{ assume z : x==0u; /* base */ refl; }\n"
                              "    successor(pred)=>{ refl; // step\n"
                              "    }\n"
                              "  }\n"
                              "}\n";
    const std::string formatted = formatted_once(input);
    CPPL_CHECK(formatted.find("    let outer : x==x = {\n"
                              "        assume h : x==x;\n"
                              "        exact h;\n"
                              "    }\n") != std::string::npos);
    CPPL_CHECK(formatted.find("        zero => {\n"
                              "            assume z : x==0u; /* base */\n"
                              "            refl;\n"
                              "        }\n") != std::string::npos);
    CPPL_CHECK(formatted.find("        successor(pred) => {\n"
                              "            refl; // step\n"
                              "        }\n") != std::string::npos);
    CPPL_CHECK_EQ(without_whitespace(formatted), without_whitespace(input));
    CPPL_CHECK_EQ(formatted_once(formatted), formatted);
}

CPPL_TEST(a_statement_holding_arms_is_indented_to_its_depth) {
    const std::string formatted = formatted_once("proof q(unsigned x) proves(x==x){\n"
                                                 "        induction x { zero=>{refl;} successor(pred)=>{refl;} }\n"
                                                 "}\n");
    CPPL_CHECK(formatted.find("{\n    induction x {\n        zero => {\n") != std::string::npos);
}

CPPL_TEST(comments_around_bindings_are_kept_in_place) {
    const std::string input = "proof p(unsigned x)\n"
                              "    proves (x == x)\n"
                              "{\n"
                              "    // the step taken first\n"
                              "    let a : x==x = k(x); // inferred next\n"
                              "    let b = k(x);\n"
                              "    /* a value */\n"
                              "    exact a;\n"
                              "}\n";
    const formatter::FormatResult result = document_result(input);
    CPPL_CHECK(result.ok);
    CPPL_CHECK(result.edits.empty());
    const std::string formatted = formatted_once("proof p(unsigned x) proves(x==x){\n"
                                                 "// the step taken first\n"
                                                 "let a:x==x=k(x); // inferred next\n"
                                                 "let b=k(x);\n"
                                                 "/* a value */\n"
                                                 "exact a;}\n");
    CPPL_CHECK(formatted.find("    // the step taken first\n"
                              "    let a : x==x = k(x); // inferred next\n"
                              "    let b = k(x);\n"
                              "    /* a value */\n"
                              "    exact a;\n") != std::string::npos);
}

// Member and index notation of a mathematical unit is postfix C++ notation:
// laid out as C++, never parted from its receiver.
CPPL_TEST(member_and_index_notation_is_laid_out_as_postfix_cpp) {
    const std::string formatted =
        formatted_once("law first(@Seq<@Z> s,@Seq<@Seq<@Z>> m,@Set<@Z> S,@N i,@N j)\n"
                       "expects(i<s.size()) expects(S.contains(s [i]))\n"
                       "proves(s[i]==at(s,i)&&m[i][j]==at(at(m,i),j)&&m[i,j]==m[i][j]&&S.contains(at(s,i)));\n");
    CPPL_CHECK(formatted.find("    expects (i < s.size())\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    expects (S.contains(s[i]))\n") != std::string::npos);
    CPPL_CHECK(formatted.find("s[i] == at(s, i)") != std::string::npos);
    CPPL_CHECK(formatted.find("m[i][j] == at(at(m, i), j)") != std::string::npos);
    CPPL_CHECK(formatted.find("m[i, j] == m[i][j]") != std::string::npos);
}
