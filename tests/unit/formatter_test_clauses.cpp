// Formatter tests (formatter_test): the clauses of laws, functions and
// loops, and refinements. formatter_test.cpp lists the canonical
// rules under test.

#include "cppl/formatter/format.hpp"
#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <cstddef>
#include <string>
#include <vector>

using namespace formatter_test_detail;

using namespace cppl;

// -----------------------------------------------------------------------------
// Laws
// -----------------------------------------------------------------------------

CPPL_TEST(law_proves_clause_moves_to_its_own_continuation_line) {
    const std::string input = "law identity(int x) proves (x == x);\n";
    CPPL_CHECK_EQ(format_text(input), "law identity(int x)\n    proves (x == x);\n");
}

CPPL_TEST(law_expects_then_proves_are_each_on_their_own_line_in_grammar_order) {
    const std::string input = "law bounded(unsigned x) expects(x<10u) proves(x+1u<=10u);\n";
    CPPL_CHECK_EQ(format_text(input), "law bounded(unsigned x)\n"
                                      "    expects (x < 10u)\n"
                                      "    proves (x + 1u <= 10u);\n");
}

CPPL_TEST(law_with_body_places_opening_brace_at_law_indentation) {
    const std::string input = "law given_zero(unsigned x) expects(x==0u) proves(x==0u){assume h:x==0u;exact h;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("law given_zero(unsigned x)\n    expects (x == 0u)\n    proves (x == 0u)\n{\n") !=
               std::string::npos);
}

CPPL_TEST(trusted_law_uses_the_same_clause_layout) {
    const std::string input = "trusted law external_fact(int x) expects(x>=0) proves(x>=0);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("trusted law external_fact(int x)\n    expects (x >= 0)\n    proves (x >= 0);\n") !=
               std::string::npos);
}

CPPL_TEST(law_nested_predicate_parentheses_are_preserved) {
    const std::string input = "law nested(int x,int y) proves(((x+y)==(y+x))&&(x==x));\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("\n    proves (") != std::string::npos);
    CPPL_CHECK(count_occurrences(formatted, "proves") == 1);
}

CPPL_TEST(law_implication_stays_inside_the_proves_predicate) {
    const std::string input = "law implication(unsigned x) proves(x==0u==>x+0u==0u);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("law implication(unsigned x)\n    proves (x == 0u ==> x + 0u == 0u);\n") !=
               std::string::npos);
}

CPPL_TEST(law_forall_form_is_not_split_into_fake_clauses) {
    const std::string input = "law all_identity() proves(forall(unsigned x){x==x});\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("\n    proves (") != std::string::npos);
    CPPL_CHECK(count_occurrences(formatted, "proves") == 1);
    CPPL_CHECK(formatted.find("forall") != std::string::npos);
}

// The names and the commas of a clause that holds a quantifier, and the premises
// beside the quantified one, are laid out as in a clause without one. What is
// quantified is not, from its first word to its last.
CPPL_TEST(premises_beside_a_quantified_one_are_laid_out) {
    CPPL_CHECK_EQ(formatted_once("law same(@Z a,@Z b) expects(idem:forall(@Z x){x*x==x},k:a==a&&-b<b ,"
                                 "exists(@Z y) { y==a },(a<b)==(b>a)) proves( forall(@Z x){x==x} );\n"),
                  "law same(@Z a, @Z b)\n"
                  "    expects (idem : forall(@Z x){x*x==x}, k : a == a && -b < b, "
                  "exists(@Z y) { y==a }, (a < b) == (b > a))\n"
                  "    proves (forall(@Z x){x==x});\n");

    const auto law_with = [](const std::string& premise) {
        return "law same(@Z a) expects(n   :" + premise + ",k:a==a ,(a<a)==(a>a)) proves(a==a);\n";
    };
    const std::string quantified = "forall(@Z x){x*x==x}";
    std::string without = formatted_once(law_with("P"));
    without.replace(without.find('P'), 1, quantified);
    CPPL_CHECK_EQ(formatted_once(law_with(quantified)), without);
}

// A comma parts two premises outside brackets and type arguments, and a colon
// ends a name only where the premise begins with one.
CPPL_TEST(a_premise_with_a_quantifier_ends_at_a_comma_between_premises) {
    CPPL_CHECK_EQ(formatted_once("law same(@Z a) expects((p?a:b)==a,q?a:b,m:@Map<@Z,@N>{}==e,"
                                 "h:a<b&&f(a,b)&&forall(@Z x,@Z y){x==y}) proves(a==a);\n"
                                 "law of_types(int x) expects(is_one<A,B>&&forall(int i){i==x}) proves(x==x);\n"),
                  "law same(@Z a)\n"
                  "    expects ((p ? a : b) == a, q ? a : b, m : @Map<@Z, @N>{} == e, "
                  "h : a<b&&f(a,b)&&forall(@Z x,@Z y){x==y})\n"
                  "    proves (a == a);\n"
                  "law of_types(int x)\n"
                  "    expects (is_one<A,B>&&forall(int i){i==x})\n"
                  "    proves (x == x);\n");
}

// A premise too long for a line breaks where it does beside a name as long as
// the quantified proposition.
CPPL_TEST(a_premise_beside_a_quantified_one_breaks_by_the_width_of_both) {
    const auto law_with = [](const std::string& premise) {
        return "law same(@Z alpha,@Z beta) expects(h:" + premise +
               ",k:alpha+beta+alpha+beta+alpha+beta+alpha+beta+alpha+beta+alpha+beta==alpha+beta+alpha) "
               "proves(beta==beta);\n";
    };
    const std::string quantified = "forall(@Z x){x*x==x}";
    const std::string name(quantified.size(), 'q');
    std::string without = formatted_once(law_with(name));
    CPPL_CHECK(without.contains(",\n             k : alpha"));
    CPPL_CHECK(without.contains(" ==\n"));
    without.replace(without.find(name), name.size(), quantified);
    CPPL_CHECK_EQ(formatted_once(law_with(quantified)), without);
}

// Two premises that compare are not the angle brackets of a template, with a
// quantified one between them and without, and those of a type stay closed up.
// The `>` of an implication closes none either.
CPPL_TEST(premises_that_compare_are_not_read_as_angle_brackets) {
    const std::string canonical =
        "law one(@Z a, @Z b, @Z c, @Z d)\n"
        "    expects (x : a < b, y : c > d)\n"
        "    proves (a < b);\n"
        "law two(@Z a, @Z b, @Z c, @Z d)\n"
        "    expects (a < b, h : forall (@Z x) { x == x }, a + b < c + d, c > d && b >= a)\n"
        "    proves (a < b);\n"
        "law typed(@Z a, @Z b, @Z c)\n"
        "    expects (a < b, s : size(@Seq<@Z>{a, b}) > c, @Seq<@Seq<@Z>>{} == e, f(a < b) > c)\n"
        "    proves (a < b);\n"
        "law implied(@Z a, @Z b, @Z c)\n"
        "    expects (h : a < b ==> P(a), k : a < b <==> P(b), b > c)\n"
        "    proves (a < c);\n";
    CPPL_CHECK_EQ(formatted_once(canonical), canonical);
    CPPL_CHECK_EQ(formatted_once("law one(@Z a,@Z b,@Z c,@Z d) expects(a<b,c>d,h:a+b<c) proves(a<b);\n"),
                  "law one(@Z a, @Z b, @Z c, @Z d)\n"
                  "    expects (a < b, c > d, h : a + b < c)\n"
                  "    proves (a < b);\n");
}

// Nor are the `<` of one operand and the `>` of the next one, `a < b && c > (d)`,
// in the clause of a declaration or a loop, a refinement or a term of a proof,
// and in a clause whose first word is too long for its line.
CPPL_TEST(operands_that_compare_are_not_read_as_angle_brackets) {
    // Each `$` stands for the predicate.
    const std::string clauses = "type Held(int v, int a, D d) = int where ($);\n"
                                "law held(int v, int a, D d)\n"
                                "    expects ($)\n"
                                "    proves ($);\n"
                                "law long_word(int v, int a, D d)\n"
                                "    proves (" +
                                std::string(110, 'n') +
                                " ||\n"
                                "            ($));\n"
                                "verified int count(int v, int a, D d)\n"
                                "    expects ($)\n"
                                "    ensures ($)\n"
                                "    decreases ($)\n"
                                "{\n"
                                "    while (v < a)\n"
                                "        invariant ($)\n"
                                "        decreases ($)\n"
                                "    {\n"
                                "        --v;\n"
                                "    }\n"
                                "    return 0;\n"
                                "}\n";
    const std::string terms = "proof known(int v, int a, D d)\n"
                              "    proves ($)\n"
                              "{\n"
                              "    let step : v == v = held($);\n"
                              "    rewrite numbers::held($, $);\n"
                              "    exact held($);\n"
                              "}\n";
    const auto with = [](std::string unit, const std::string& predicate) {
        for (std::size_t at = unit.find('$'); at != std::string::npos; at = unit.find('$', at)) {
            unit.replace(at, 1, predicate);
        }
        return unit;
    };
    for (const std::string predicate :
         {"v < 1000 && v > -1000", "v < a || v > (d)", "v < a && v > d.e", "v < a ? v > (d) : v > -1",
          "v < a ==> v > (d)", "v < a <==> v > -1", "f(v < a ==> v > (d)) && v < a ==> v > -1",
          "is_one<(A < B)>(v) && v < a ==> v > d.e"}) {
        std::string joined = predicate;
        std::erase(joined, ' ');
        CPPL_CHECK_EQ(formatted_once(with(clauses, joined)), with(clauses, predicate));
        if (!predicate.contains("==>")) { // a term is C++
            CPPL_CHECK_EQ(formatted_once(with(terms, joined)), with(terms, predicate));
        }
    }
}

// Such a clause breaks between two premises where one without a quantifier
// does: behind a comma whose next premise does not fit, behind a quantified
// proposition over several lines and after a line comment. A line break written
// between two premises is no other one.
CPPL_TEST(a_clause_with_a_quantifier_breaks_after_its_commas) {
    const std::string premises = "h : forall(@Z x){x*x==x}, k : alpha + beta + alpha == beta + alpha + beta,\n"
                                 "             m : beta + alpha + beta == alpha + beta + alpha, "
                                 "exists(@Z y){y==alpha + beta}, n : alpha == beta";
    std::string on_one_line = premises;
    for (std::size_t at = on_one_line.find('\n'); at != std::string::npos; at = on_one_line.find('\n', at)) {
        on_one_line.replace(at, on_one_line.find_first_not_of(' ', at + 1) - at, " ");
    }
    CPPL_CHECK_EQ(formatted_once("law same(@Z alpha, @Z beta) expects(" + on_one_line + ") proves(alpha==alpha);\n"),
                  "law same(@Z alpha, @Z beta)\n"
                  "    expects (" +
                      premises +
                      ")\n"
                      "    proves (alpha == alpha);\n");
    CPPL_CHECK_EQ(formatted_once("law same(@Z a)\n"
                                 "    expects (g:a==a,\n"
                                 "             h:forall(@Z x){\n"
                                 "                 x==x\n"
                                 "             },\n"
                                 "             k:a==a, // k\n"
                                 "             m /* m */:   a==a,n:a==a)\n"
                                 "    proves (a == a);\n"),
                  "law same(@Z a)\n"
                  "    expects (g : a == a, h : forall(@Z x){\n"
                  "                 x==x\n"
                  "             },\n"
                  "             k : a == a, // k\n"
                  "             m /* m */ : a == a, n : a == a)\n"
                  "    proves (a == a);\n");
    CPPL_CHECK_EQ(formatted_once("law same(@Z a) expects(h:forall(@Z x){\n"
                                 "  x==x\n"
                                 "}, k:a==a,m:a==a) proves(a==a);\n"),
                  "law same(@Z a)\n"
                  "    expects (h : forall(@Z x){\n"
                  "  x==x\n"
                  "},\n"
                  "             k : a == a, m : a == a)\n"
                  "    proves (a == a);\n");
}

// A quantified premise too long for its line begins behind the '(' like any
// other, and what follows it is aligned there.
CPPL_TEST(a_quantified_premise_too_long_for_its_line_stands_behind_the_parenthesis) {
    const std::string premise = "h : forall(@Z x, @Z y){ (x + y + " + std::string(90, '1') + ") * x == x * (y + x) }";
    CPPL_CHECK_EQ(formatted_once("law same(@Z a, @Z b) expects(" + premise + ",k:a==b,\nm:b==a) proves(a==b);\n"),
                  "law same(@Z a, @Z b)\n"
                  "    expects (" +
                      premise +
                      ",\n"
                      "             k : a == b, m : b == a)\n"
                      "    proves (a == b);\n");
}

// Below a line comment behind its '(' a predicate is indented from the clause,
// one level deeper than its keyword.
CPPL_TEST(a_predicate_below_a_comment_behind_the_parenthesis_is_indented_from_its_clause) {
    CPPL_CHECK_EQ(formatted_once("struct s {\n"
                                 "    verified int f(int n) const expects(// why\n"
                                 "n>0&&n<9) ensures(result==n){return n;}\n"
                                 "};\n"
                                 "law g(int n) proves(// why\n"
                                 "n==n);\n"),
                  "struct s {\n"
                  "    verified int f(int n) const\n"
                  "        expects ( // why\n"
                  "            n > 0 && n < 9)\n"
                  "        ensures (result == n)\n"
                  "    {\n"
                  "        return n;\n"
                  "    }\n"
                  "};\n"
                  "law g(int n)\n"
                  "    proves ( // why\n"
                  "        n == n);\n");
}

// The further lines of a predicate are aligned behind the '(' of its clause,
// wherever the clause stands: its name, the declaration's depth and the line of
// a loop below an `if` without braces all move it.
CPPL_TEST(a_predicate_too_long_for_its_line_is_aligned_behind_its_parenthesis) {
    const std::string left = "self != 1111111111u && self != 2222222222u && self != 3333333333u && self != 4444444444u";
    const std::string right = "self != 5555555555u";
    const auto broken = [&](const std::string& head, std::size_t column) {
        return std::string(column, ' ') + head + " (" + left + " &&\n" + std::string(column + head.size() + 2, ' ') +
               right + ")";
    };
    const std::string written = "(" + left + "&&" + right + ")";
    CPPL_CHECK_EQ(formatted_once("law kept(unsigned self) expects" + written + " proves" + written + ";\n" +
                                 "struct s{\nverified unsigned f(unsigned self) const expects" + written + " ensures" +
                                 written + " decreases" + written + "{\n" + "if(self>0u)\nwhile(self>1u) invariant" +
                                 written + " decreases" + written + "{--self;}\nreturn self;}\n};\n"),
                  "law kept(unsigned self)\n" + broken("expects", 4) + "\n" + broken("proves", 4) +
                      ";\n"
                      "struct s {\n"
                      "    verified unsigned f(unsigned self) const\n" +
                      broken("expects", 8) + "\n" + broken("ensures", 8) + "\n" + broken("decreases", 8) +
                      "\n"
                      "    {\n"
                      "        if (self > 0u)\n"
                      "            while (self > 1u)\n" +
                      broken("invariant", 16) + "\n" + broken("decreases", 16) +
                      "\n"
                      "            {\n"
                      "                --self;\n"
                      "            }\n"
                      "        return self;\n"
                      "    }\n"
                      "};\n");
}

// A clause may fill its line. What stands behind the last one on that line, a
// `;` or a pure specifier, takes room there; the '{' of a body does not.
CPPL_TEST(a_clause_fills_its_line_with_what_stands_behind_it) {
    constexpr std::size_t kColumnLimit = 120;
    const auto check = [](const std::string& before, const std::string& written, const std::string& laid_out,
                          const std::string& after) {
        const std::size_t behind_the_parenthesis = before.size() - before.rfind('\n') - 1;
        const std::size_t room = kColumnLimit - behind_the_parenthesis - laid_out.find('\n');
        const std::string left = std::string(40, 'a') + " &&";
        const std::string fits = left + " " + std::string(room - left.size() - 1, 'b');
        const std::string broken =
            left + "\n" + std::string(behind_the_parenthesis, ' ') + fits.substr(left.size() + 1);
        CPPL_CHECK_EQ(formatted_once(before + fits + written + after), before + fits + laid_out + after);
        CPPL_CHECK_EQ(formatted_once(before + fits + "b" + written + after), before + broken + "b" + laid_out + after);
    };
    check("verified bool filled(bool a)\n    ensures (", ")\n", ")\n", "{\n    return a;\n}\n");
    check("law filled(bool a)\n    proves (", ") ;\n", ");\n", "law other(bool a)\n    proves (a);\n");
    check("struct s {\n    virtual verified bool filled(bool a) const\n        ensures (", ")=0;\n", ") = 0;\n",
          "};\n");
}

// `// clang-format off` holds for the predicates below it, up to the comment
// that ends it.
CPPL_TEST(a_predicate_below_clang_format_off_is_kept) {
    CPPL_CHECK_EQ(formatted_once("// clang-format off\n"
                                 "law one(int x)\n"
                                 "    expects (x<1 /* kept */)\n"
                                 "    proves (x==x);\n"
                                 "// clang-format on\n"
                                 "law two(int x)\n"
                                 "    expects (x<1)\n"
                                 "    proves (x==x);\n"),
                  "// clang-format off\n"
                  "law one(int x)\n"
                  "    expects (x<1 /* kept */)\n"
                  "    proves (x==x);\n"
                  "// clang-format on\n"
                  "law two(int x)\n"
                  "    expects (x < 1)\n"
                  "    proves (x == x);\n");
    const std::string below_off = "verified int counted(int x)\n"
                                  "    ensures (result == x)\n"
                                  "{\n"
                                  "    // clang-format off\n"
                                  "    while (x>0)\n"
                                  "        invariant (x>0||x==0)\n"
                                  "    {\n"
                                  "    }\n"
                                  "    // clang-format on\n";
    CPPL_CHECK_EQ(formatted_once(below_off + "    while (x>0)\n"
                                             "        invariant (x>0||x==0)\n"
                                             "    {\n"
                                             "    }\n"
                                             "    return x;\n"
                                             "}\n"
                                             "law three(int x)\n"
                                             "    proves (x==x);\n"),
                  below_off + "    while (x > 0)\n"
                              "        invariant (x > 0 || x == 0)\n"
                              "    {\n"
                              "    }\n"
                              "    return x;\n"
                              "}\n"
                              "law three(int x)\n"
                              "    proves (x == x);\n");
}

CPPL_TEST(law_formal_equality_stays_inside_clause) {
    const std::string input = "law eq(unsigned x) proves(Eq<unsigned>(x,x));\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("\n    proves (") != std::string::npos);
    CPPL_CHECK(formatted.find("Eq<unsigned>") != std::string::npos);
}

CPPL_TEST(class_scope_law_clauses_indent_relative_to_the_law_declaration) {
    const std::string input = "struct Box {\nlaw identity(int x) proves(x==x);\n};\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("    law identity(int x)\n        proves (x == x);\n") != std::string::npos);
}

CPPL_TEST(already_canonical_law_is_a_no_op) {
    const std::string input = "law identity(int x)\n    proves (x == x);\n";
    const formatter::FormatResult result = document_result(input);
    CPPL_CHECK(result.ok);
    CPPL_CHECK(result.edits.empty());
}

CPPL_TEST(comments_in_law_predicates_survive_formatting) {
    const std::string input = "law commented(int x) proves(/* identity */x==x);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("/* identity */") != std::string::npos);
    CPPL_CHECK(formatted.find("\n    proves (") != std::string::npos);
}

// -----------------------------------------------------------------------------
// Function contracts, modifiers, and ordinary declarators
// -----------------------------------------------------------------------------

CPPL_TEST(function_expects_clause_gets_canonical_spacing_and_line_placement) {
    const std::string input = "verified int f(int x) expects(x>=0){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("verified int f(int x)\n    expects (x >= 0)\n{\n") != std::string::npos);
}

CPPL_TEST(function_ensures_clause_gets_canonical_spacing_and_line_placement) {
    const std::string input = "verified int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("verified int f(int x)\n    ensures (result == x)\n{\n") != std::string::npos);
}

CPPL_TEST(function_expects_then_ensures_stay_in_source_and_grammar_order) {
    const std::string input = "verified int f(int x) expects(x>=0) ensures(result>=0){return x;}\n";
    CPPL_CHECK_EQ(format_text(input), "verified int f(int x)\n"
                                      "    expects (x >= 0)\n"
                                      "    ensures (result >= 0)\n"
                                      "{\n"
                                      "    return x;\n"
                                      "}\n");
}

CPPL_TEST(function_decreases_clause_gets_its_own_continuation_line) {
    const std::string input = "pure unsigned gcd(unsigned a,unsigned b) decreases(b){return b==0u?a:gcd(b,a%b);}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("pure unsigned gcd(unsigned a, unsigned b)\n    decreases (b)\n{\n") !=
               std::string::npos);
}

CPPL_TEST(function_all_three_clause_kinds_use_expects_ensures_decreases_order) {
    const std::string input =
        "verified pure unsigned f(unsigned x) expects(x>0u) ensures(result>0u) decreases(x){return x;}\n";
    const std::string formatted = format_text(input);
    const std::size_t expects_pos = formatted.find("expects (");
    const std::size_t ensures_pos = formatted.find("ensures (");
    const std::size_t decreases_pos = formatted.find("decreases (");
    CPPL_CHECK(expects_pos != std::string::npos);
    CPPL_CHECK(ensures_pos != std::string::npos);
    CPPL_CHECK(decreases_pos != std::string::npos);
    CPPL_CHECK(expects_pos < ensures_pos);
    CPPL_CHECK(ensures_pos < decreases_pos);
    CPPL_CHECK(formatted.find("\n{\n", decreases_pos) != std::string::npos);
}

CPPL_TEST(contracted_function_declaration_ends_with_semicolon_without_inventing_a_brace) {
    const std::string input = "verified int f(int x) expects(x>=0) ensures(result>=0);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK_EQ(formatted, "verified int f(int x)\n"
                             "    expects (x >= 0)\n"
                             "    ensures (result >= 0);\n");
}

CPPL_TEST(verified_pure_order_is_preserved) {
    const std::string input = "verified pure int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("verified pure int f(int x)\n") != std::string::npos);
}

CPPL_TEST(static_precedes_verified_modifier) {
    const std::string input = "static verified int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("static verified int f(int x)\n") != std::string::npos);
}

CPPL_TEST(inline_precedes_verified_pure_modifiers) {
    const std::string input = "inline verified pure int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("inline verified pure int f(int x)\n") != std::string::npos);
}

CPPL_TEST(constexpr_precedes_verified_pure_modifiers) {
    const std::string input = "constexpr verified pure int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("constexpr verified pure int f(int x)\n") != std::string::npos);
}

CPPL_TEST(consteval_precedes_verified_pure_modifiers) {
    const std::string input = "consteval verified pure int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("consteval verified pure int f(int x)\n") != std::string::npos);
}

// The formatter lexes the source as written, not the preprocessed text the
// compiler recognizes, so a macro that expands to `verified` is just an
// identifier here. The clauses are still laid out: which specifier happens to
// precede a contract must not decide whether it gets canonical form.
CPPL_TEST(macro_spelled_specifier_still_formats_the_contract) {
    const std::string input = "#define V verified\nV int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("V int f(int x)\n    ensures (result == x)\n") != std::string::npos);
}

// A macro a clause invokes may state C++L's implication in its body, which
// clang-format would split into `==` and `>`; the directive is left as
// written, every line a backslash continues it over included.
CPPL_TEST(macro_stating_an_implication_is_left_as_written) {
    const std::string input = "#define CASES(whole, count) \\\n"
                              "    ((count) == 0 ==> (whole) == 1) && \\\n"
                              "    ((count) == 1 ==> (whole) == 10)\n"
                              "int f();\n";
    CPPL_CHECK_EQ(format_text(input), input);
}

// Every byte of a directive spelling C++L is kept, the spacing inside it that
// clang-format would change included, while the code after it is still laid
// out.
CPPL_TEST(directive_spelling_cppl_keeps_every_byte) {
    const std::string implication = "#define  CASES( whole ,count )\t\\\n"
                                    "   ((count)==0==>  (whole)==1)   \\\n"
                                    "  &&((count)==1  ==>(whole)==10)\n";
    const std::string clause = "#define CLAIM( e )   ensures (result==\\\n"
                               "      (e))\n";
    CPPL_CHECK_EQ(format_text(implication + clause + "int  f( );\n"), implication + clause + "int f();\n");
}

// SPEC: CASE-004 WORD-003
// The arrow of a proof arm or of a match arm in a macro's body is `=` and `>`
// to clang-format, which writes them apart, `Red = > Blue`, so the expansion
// no longer parses. The directive is left as written. The three-way
// comparison of C++ holds the same two characters and is laid out as C++.
CPPL_TEST(macro_holding_the_arrow_of_an_arm_is_left_as_written) {
    const std::string arms = "#define OTHERS Flag::off => {} unnamed(v) => {}\n"
                             "#define  FLIPPED( c )  match(c) {Red=>Blue, Blue  =>  Red}\n";
    CPPL_CHECK_EQ(format_text(arms + "int  f( );\n"), arms + "int f();\n");
    CPPL_CHECK_EQ(format_text("#define  ORDER( a,b )  ((a)<=>(b))\n"), "#define ORDER(a, b) ((a) <=> (b))\n");
}

// The lines a macro is continued over are part of its directive, not
// declarations, so a verified function after it, whose clause invokes it, is
// still laid out as C++L: each clause on its own line, `expects (` spaced, the
// implication kept, and the brace on a line of its own.
CPPL_TEST(contract_invoking_a_continued_macro_is_laid_out_as_cppl) {
    const std::string macro = "#define CASES(whole, count) \\\n"
                              "    ((count) == 0 ==> (whole) == 1) && \\\n"
                              "    ((count) == 1 ==> (whole) == 10)\n";
    const std::string input = macro + "verified int one(int value, int count) expects(count==0) "
                                      "ensures (value != 0 ==> CASES(result, count)) {return 1;}\n";
    CPPL_CHECK_EQ(format_text(input), macro + "verified int one(int value, int count)\n"
                                              "    expects (count == 0)\n"
                                              "    ensures (value != 0 ==> CASES(result, count))\n"
                                              "{\n"
                                              "    return 1;\n"
                                              "}\n");
}

CPPL_TEST(unrecognized_leading_specifier_still_formats_the_contract) {
    const std::string input = "inline int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("inline int f(int x)\n    ensures (result == x)\n") != std::string::npos);
}

CPPL_TEST(contract_with_no_specifier_at_all_still_formats) {
    const std::string input = "int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("int f(int x)\n    ensures (result == x)\n") != std::string::npos);
}

CPPL_TEST(noexcept_remains_in_ordinary_declarator_before_contract_clauses) {
    const std::string input = "verified int f(int x) noexcept ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("verified int f(int x) noexcept\n    ensures (result == x)\n") != std::string::npos);
}

CPPL_TEST(trailing_return_type_remains_before_contract_clauses) {
    const std::string input = "verified auto f(int x)->int ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("verified auto f(int x) -> int\n    ensures (result == x)\n") != std::string::npos);
}

CPPL_TEST(member_const_qualifier_remains_before_contract_clauses) {
    const std::string input = "struct S {\nverified int get() const ensures(result>=0){return 0;}\n};\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("    verified int get() const\n        ensures (result >= 0)\n    {\n") !=
               std::string::npos);
}

CPPL_TEST(member_reference_qualifier_remains_before_contract_clauses) {
    const std::string input = "struct S {\nverified int get() & ensures(result>=0){return 0;}\n};\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("get() &\n        ensures (result >= 0)\n") != std::string::npos);
}

CPPL_TEST(override_remains_before_contract_clauses) {
    const std::string input =
        "struct D {\nvirtual verified int f(int x) const override ensures(result==x){return x;}\n};\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("virtual verified int f(int x) const override\n        ensures (result == x)\n") !=
               std::string::npos);
}

CPPL_TEST(template_declaration_keeps_template_header_and_formats_contract) {
    const std::string input = "template<typename T>\nverified T identity(T x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("template <typename T>\nverified T identity(T x)\n    ensures (result == x)\n") !=
               std::string::npos);
}

CPPL_TEST(namespace_scope_indentation_is_respected_for_contract_clauses) {
    const std::string input = "namespace n {\nverified int f(int x) ensures(result==x){return x;}\n}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("verified int f(int x)\n    ensures (result == x)\n{\n") != std::string::npos);
}

// A linkage specification's block indents its declarations no more than
// namespace scope does, so its verified function's clauses and body are laid
// out as there, and the layout once indented a level too far is put back.
CPPL_TEST(linkage_block_lays_out_its_verified_function_as_namespace_scope) {
    const std::string canonical = "extern \"C\" {\n"
                                  "\n"
                                  "verified int half(int value)\n"
                                  "    expects (value >= 0)\n"
                                  "    ensures (result >= 0 && result <= value)\n"
                                  "{\n"
                                  "    return value / 2;\n"
                                  "}\n"
                                  "}\n";
    CPPL_CHECK_EQ(format_text(canonical), canonical);
    const std::string indented = "extern \"C\" {\n"
                                 "\n"
                                 "verified int half(int value)\n"
                                 "        expects (value >= 0)\n"
                                 "        ensures (result >= 0 && result <= value)\n"
                                 "    {\n"
                                 "    return value / 2;\n"
                                 "}\n"
                                 "}\n";
    CPPL_CHECK_EQ(format_text(indented), canonical);
}

CPPL_TEST(linkage_block_lays_out_each_of_two_verified_functions_as_namespace_scope) {
    const std::string input = "extern \"C\" {\n"
                              "verified int half(int value) expects(value>=0) ensures(result>=0&&result<=value)"
                              "{return value/2;}\n"
                              "verified int twice(int value) expects (value<1000) ensures(result==value*2)"
                              "{return value*2;}\n"
                              "}\n";
    CPPL_CHECK_EQ(format_text(input), "extern \"C\" {\n"
                                      "verified int half(int value)\n"
                                      "    expects (value >= 0)\n"
                                      "    ensures (result >= 0 && result <= value)\n"
                                      "{\n"
                                      "    return value / 2;\n"
                                      "}\n"
                                      "verified int twice(int value)\n"
                                      "    expects (value < 1000)\n"
                                      "    ensures (result == value * 2)\n"
                                      "{\n"
                                      "    return value * 2;\n"
                                      "}\n"
                                      "}\n");
}

CPPL_TEST(comments_inside_contract_predicate_are_preserved) {
    const std::string input = "verified int f(int x) ensures(/*same*/result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("/*same*/") != std::string::npos);
    CPPL_CHECK(formatted.find("\n    ensures (") != std::string::npos);
}

CPPL_TEST(line_comment_between_contract_clauses_is_preserved) {
    const std::string input = "verified int f(int x)\n"
                              "    expects (x >= 0)\n"
                              "    // normal return stays nonnegative\n"
                              "    ensures (result >= 0)\n"
                              "{\n"
                              "    return x;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("// normal return stays nonnegative") != std::string::npos);
    CPPL_CHECK(formatted.find("expects (x >= 0)") != std::string::npos);
    CPPL_CHECK(formatted.find("ensures (result >= 0)") != std::string::npos);
}

CPPL_TEST(attribute_stays_with_the_ordinary_declaration) {
    const std::string input = "[[nodiscard]] static verified int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("[[nodiscard]] static verified int f(int x)\n") != std::string::npos);
}

CPPL_TEST(pure_function_without_verified_still_uses_contract_layout) {
    const std::string input = "pure int f(int x) ensures(result==x){return x;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("pure int f(int x)\n    ensures (result == x)\n{\n") != std::string::npos);
}

CPPL_TEST(already_canonical_verified_function_is_a_no_op) {
    const std::string input =
        "verified int f(int x)\n    expects (x >= 0)\n    ensures (result >= 0)\n{\n    return x;\n}\n";
    const formatter::FormatResult result = document_result(input);
    CPPL_CHECK(result.ok);
    CPPL_CHECK(result.edits.empty());
}

// -----------------------------------------------------------------------------
// Loop clauses
// -----------------------------------------------------------------------------

CPPL_TEST(while_invariant_moves_to_its_own_indented_continuation_line) {
    const std::string input = "verified unsigned count() ensures(result==3u){\n"
                              "unsigned i=0u;\n"
                              "while(i<3u) invariant(i<=3u){++i;}\n"
                              "return i;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("while (i < 3u)\n        invariant (i <= 3u)\n    {\n") != std::string::npos);
}

CPPL_TEST(while_invariant_then_decreases_use_grammar_order) {
    const std::string input = "verified unsigned f(unsigned n) ensures(result==n){\n"
                              "while(n>0u) invariant(n>=0u) decreases(n){--n;}\n"
                              "return n;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("while (n > 0u)\n        invariant (n >= 0u)\n        decreases (n)\n    {\n") !=
               std::string::npos);
}

CPPL_TEST(for_loop_invariant_moves_to_its_own_line) {
    const std::string input = "verified unsigned f() ensures(result==3u){\n"
                              "unsigned n=0u;\n"
                              "for(unsigned i=0u;i<3u;++i) invariant(i<=3u){++n;}\n"
                              "return n;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("invariant (i <= 3u)\n    {") != std::string::npos);
}

CPPL_TEST(for_loop_invariant_then_decreases_are_separate_lines) {
    const std::string input = "verified unsigned f(unsigned n) ensures(result==0u){\n"
                              "for(;n>0u;--n) invariant(n>=0u) decreases(n){}\n"
                              "return n;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    const std::size_t invariant = formatted.find("invariant (");
    const std::size_t decreases = formatted.find("decreases (", invariant);
    CPPL_CHECK(invariant != std::string::npos);
    CPPL_CHECK(decreases != std::string::npos);
    CPPL_CHECK(invariant < decreases);
}

CPPL_TEST(range_for_invariant_is_formatted_as_a_loop_clause) {
    const std::string input = "verified int f(int (&xs)[3]) ensures(result>=0){\n"
                              "for(int x:xs) invariant(x>=0){}\n"
                              "return 0;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("invariant (x >= 0)\n") != std::string::npos);
}

CPPL_TEST(do_loop_invariant_follows_do_header_and_precedes_body) {
    const std::string input = "verified int f(int n) ensures(result>=0){\n"
                              "do invariant(n>=0){--n;} while(n>0);\n"
                              "return n;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("do\n        invariant (n >= 0)\n    {\n") != std::string::npos);
}

CPPL_TEST(nested_loop_clause_indentation_tracks_nesting_depth) {
    const std::string input = "verified int f(int n) ensures(result>=0){\n"
                              "while(n>0) invariant(n>=0){\n"
                              "while(n>1) invariant(n>=1){--n;}\n"
                              "--n;\n"
                              "}\n"
                              "return n;\n"
                              "}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("while (n > 0)\n        invariant (n >= 0)\n    {\n") != std::string::npos);
    CPPL_CHECK(formatted.find("        while (n > 1)\n            invariant (n >= 1)\n        {\n") !=
               std::string::npos);
}

// The clauses and the '{' of a loop follow the line of the loop, wherever a
// statement of C++ stands: below an `if` or an `else` without braces and under
// a label it is deeper than the braces around it say.
CPPL_TEST(a_loops_clauses_follow_its_line_below_an_unbraced_control_and_a_label) {
    CPPL_CHECK_EQ(formatted_once("verified int f(int n) ensures(result>=0){\n"
                                 "if(n>1)if(n>2)while(n>0) invariant(n>=0){--n;}\n"
                                 "else do invariant(n>=0){--n;}while(n>0);\n"
                                 "switch(n){case 1:for(;n>0;--n) invariant(n>=0) decreases(n){}}\n"
                                 "return n;}\n"),
                  "verified int f(int n)\n"
                  "    ensures (result >= 0)\n"
                  "{\n"
                  "    if (n > 1)\n"
                  "        if (n > 2)\n"
                  "            while (n > 0)\n"
                  "                invariant (n >= 0)\n"
                  "            {\n"
                  "                --n;\n"
                  "            }\n"
                  "        else\n"
                  "            do\n"
                  "                invariant (n >= 0)\n"
                  "            {\n"
                  "                --n;\n"
                  "            } while (n > 0);\n"
                  "    switch (n) {\n"
                  "        case 1:\n"
                  "            for (; n > 0; --n)\n"
                  "                invariant (n >= 0)\n"
                  "                decreases (n)\n"
                  "            {\n"
                  "            }\n"
                  "    }\n"
                  "    return n;\n"
                  "}\n");
}

CPPL_TEST(loop_opening_brace_returns_to_loop_header_indentation_after_clauses) {
    const std::string input = "verified int f(int n) ensures(result>=0){while(n>0) invariant(n>=0){--n;}return n;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("    while (n > 0)\n        invariant (n >= 0)\n    {\n") != std::string::npos);
}

CPPL_TEST(ordinary_loop_without_cppl_clause_keeps_ordinary_clang_format_shape) {
    const std::string input = "void f(){while(true){break;}}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("while (true) {") != std::string::npos);
    CPPL_CHECK(formatted.find("\n        invariant (") == std::string::npos);
}

CPPL_TEST(already_canonical_loop_clause_layout_is_idempotent) {
    const std::string input = "verified int f(int n)\n"
                              "    ensures (result >= 0)\n"
                              "{\n"
                              "    while (n > 0)\n"
                              "        invariant (n >= 0)\n"
                              "    {\n"
                              "        --n;\n"
                              "    }\n"
                              "    return n;\n"
                              "}\n";
    const std::string once = format_text(input);
    const std::string twice = format_text(once);
    CPPL_CHECK_EQ(once, twice);
}

// SPEC: UNSAFE-001
// An unsafe block is laid out as the compound statement it delimits, with the
// keyword where the statement begins, and an unsafe declaration keeps its
// specifier in front of the return type.
CPPL_TEST(unsafe_blocks_and_declarations_are_laid_out_like_the_cpp_they_delimit) {
    const std::string input = "unsafe   unsigned read_device();\n"
                              "verified unsigned f(unsigned x)\n"
                              "    ensures (result == x)\n"
                              "{\n"
                              "    unsigned y = 0u;\n"
                              "  unsafe   {\n"
                              "y = read_device();\n"
                              "    }\n"
                              "    return x;\n"
                              "}\n";
    const std::string once = format_text(input);
    CPPL_CHECK(once.find("unsafe unsigned read_device();\n") != std::string::npos);
    CPPL_CHECK(once.find("\n    unsafe {\n        y = read_device();\n    }\n") != std::string::npos);
    CPPL_CHECK_EQ(format_text(once), once);
}

// SPEC: TERMINATION-004
// A lexicographic measure is one clause, laid out as one, its components
// separated as any comma-separated list is.
CPPL_TEST(a_lexicographic_measure_is_one_clause_on_functions_and_loops) {
    const std::string input = "verified unsigned f(unsigned m,unsigned n) ensures (result == 0u) decreases (m,n)\n"
                              "{\n"
                              "    unsigned r = m;\n"
                              "    while (r > 0u) invariant (r <= m) decreases (r,n) { --r; }\n"
                              "    return r;\n"
                              "}\n";
    const std::string once = format_text(input);
    CPPL_CHECK(once.find("\n    decreases (m, n)\n") != std::string::npos);
    CPPL_CHECK(once.find("\n        decreases (r, n)\n") != std::string::npos);
    CPPL_CHECK_EQ(format_text(once), once);
}

// SPEC: GHOST-001
// A ghost declaration is laid out as the declaration it prefixes, with the word
// where the statement begins.
CPPL_TEST(ghost_declarations_are_laid_out_like_the_declaration_they_prefix) {
    const std::string input = "verified unsigned f(unsigned x)\n"
                              "    ensures (result == x)\n"
                              "{\n"
                              "      ghost   unsigned seen=x;\n"
                              "    while (seen > x)\n"
                              "        invariant (seen >= x)\n"
                              "    {\n"
                              "  ghost bool   odd = (seen % 2u) == 1u;\n"
                              "    }\n"
                              "    return x;\n"
                              "}\n";
    const std::string once = format_text(input);
    CPPL_CHECK(once.find("\n    ghost unsigned seen = x;\n") != std::string::npos);
    CPPL_CHECK(once.find("\n        ghost bool odd = (seen % 2u) == 1u;\n") != std::string::npos);
    CPPL_CHECK_EQ(format_text(once), once);
}

// -----------------------------------------------------------------------------
// Refinements: where stays attached
// -----------------------------------------------------------------------------

CPPL_TEST(refinement_where_stays_attached_to_the_declaration) {
    const std::string input = "type NonNegative = int where (self >= 0);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("type NonNegative = int where (self >= 0);") != std::string::npos);
    CPPL_CHECK(formatted.find("\n    where (") == std::string::npos);
}

CPPL_TEST(indexed_refinement_where_stays_attached) {
    const std::string input = "type Index(std::size_t n)=std::size_t where(self<n);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("where (self < n);") != std::string::npos);
    CPPL_CHECK(formatted.find("\n    where (") == std::string::npos);
}

CPPL_TEST(refinement_predicate_with_conjunction_remains_one_where_predicate) {
    const std::string input = "type Percentage=int where(self>=0&&self<=100);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(count_occurrences(formatted, "where") == 1);
    CPPL_CHECK(formatted.find("where (self >= 0 && self <= 100);") != std::string::npos);
}

CPPL_TEST(refinement_is_not_relocated_when_neighboring_contract_is_formatted) {
    const std::string input = "type Percentage = int where (self >= 0 && self <= 100);\n"
                              "verified Percentage half() ensures(result==50){return 50;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("type Percentage = int where (self >= 0 && self <= 100);\n") != std::string::npos);
    CPPL_CHECK(formatted.find("half()\n    ensures (result == 50)\n{") != std::string::npos);
}

CPPL_TEST(multiple_refinements_each_keep_where_attached) {
    const std::string input = "type NonNegative=int where(self>=0);\n"
                              "type Percentage=NonNegative where(self<=100);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(count_occurrences(formatted, " where (") == 2);
    CPPL_CHECK(formatted.find("\n    where (") == std::string::npos);
}

CPPL_TEST(ordinary_cpp_identifier_named_where_is_not_treated_as_refinement_syntax) {
    const std::string input = "int where=1;\nint f(){return where;}\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("int where = 1;") != std::string::npos);
    CPPL_CHECK(formatted.find("\n    where (") == std::string::npos);
}

CPPL_TEST(already_canonical_refinement_is_a_no_op) {
    const std::string input = "type NonNegative = int where (self >= 0);\n";
    const formatter::FormatResult result = document_result(input);
    CPPL_CHECK(result.ok);
    CPPL_CHECK(result.edits.empty());
}

CPPL_TEST(unicode_comment_on_refinement_line_is_preserved) {
    const std::string input = "type Percentage=int where(self>=0&&self<=100); // procent — 0…100\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("procent — 0…100") != std::string::npos);
    CPPL_CHECK(formatted.find("where (self >= 0 && self <= 100)") != std::string::npos);
}
