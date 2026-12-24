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

// A predicate is an expression: `&&`, `*` and `&` in it are operators, spaced
// on both sides wherever they stand, also in the antecedent of a connective
// and at the start of a clause on a declaration's line, where clang-format
// alone reads declarators (`a < b&& b < c`, `x* y`).
CPPL_TEST(operators_before_a_connective_are_spaced_as_operators) {
    const std::string input = "law order(int a,int b,int c) proves(a<b&&b<c==>a<c);\n"
                              "law scaled(int x,int y) proves(x*y>0&&x&y==>x!=0);\n"
                              "law swapped(int x,int y) proves(x*y==y*x);\n"
                              "verified bool within(int v,int low,int high) "
                              "ensures(v>=low&&v<=high<==>result) { return v>=low&&v<=high; }\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("    proves (a < b && b < c ==> a < c);\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    proves (x * y > 0 && x & y ==> x != 0);\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    proves (x * y == y * x);\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    ensures (v >= low && v <= high <==> result)\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    return v >= low && v <= high;\n") != std::string::npos);
    CPPL_CHECK_EQ(without_whitespace(formatted), without_whitespace(input));
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

// The same spacing comes back from a predicate written as clang-format alone
// would lay it out, and a unary operator after a connective stays unary.
CPPL_TEST(declarator_spacing_in_a_predicate_is_repaired) {
    const std::string input = "struct Cell { int level; };\n"
                              "verified bool full(const Cell* p,bool q,int x)\n"
                              "    expects (q&& p != nullptr ==> p->level > 0)\n"
                              "    ensures (x* 2 > 0 ==> *&q == !result);\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("verified bool full(const Cell* p, bool q, int x)\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    expects (q && p != nullptr ==> p->level > 0)\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    ensures (x * 2 > 0 ==> *&q == !result);\n") != std::string::npos);
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

CPPL_TEST(equivalence_in_a_mathematical_law_is_spaced) {
    const std::string input = "law same(@Prop P,@Prop Q) expects(P<==>Q) proves(Q<==>P);\n";
    CPPL_CHECK_EQ(format_text(input), "law same(@Prop P, @Prop Q)\n"
                                      "    expects (P <==> Q)\n"
                                      "    proves (Q <==> P);\n");
}

// A product or a mask after the name that begins a predicate, a premise or an
// argument, one of a template included, stays an operator before a parenthesis
// and before a `*` that reads through a pointer, where clang-format reads a
// declarator in template arguments and anywhere but in a condition
// (`a *(b + c)`, `a **p`). The stars of a type and of a prefix stay theirs.
CPPL_TEST(a_product_before_a_parenthesis_is_no_declarator) {
    const std::string input =
        "struct Cell { int level; };\n"
        "law spread(@Z a,@Z b,@Z c) expects(h:a*(b+c)==c,g:c*(a+b)==a) proves(a*(b+c)==a*b+a*c);\n"
        "verified int f(int a,int b,const int* p,const Cell* s) expects(p!=nullptr&&s!=nullptr) "
        "expects(a**p>=0) expects(s->level*(a+b)>=0) expects(a&(b|1)) expects(g(a*(b+1),b&(a|1))) "
        "expects(static_cast<const int**>(q)!=nullptr) expects(not*(p+1)) "
        "expects(at<a*(b+1),b&(a|1),a**p>(b)) ensures(result==a*(b+1));\n"
        "type Even = int where (self*(self+1)>=0);\n";
    const std::string formatted = format_text(input);
    for (const char* line :
         {"    expects (h : a * (b + c) == c, g : c * (a + b) == a)\n", "    proves (a * (b + c) == a * b + a * c);\n",
          "    expects (a * *p >= 0)\n", "    expects (s->level * (a + b) >= 0)\n", "    expects (a & (b | 1))\n",
          "    expects (g(a * (b + 1), b & (a | 1)))\n", "    expects (static_cast<const int **>(q) != nullptr)\n",
          "    expects (not *(p + 1))\n", "    expects (at<a * (b + 1), b & (a | 1), a * *p>(b))\n",
          "    ensures (result == a * (b + 1));\n", "type Even = int where (self * (self + 1) >= 0);\n"}) {
        CPPL_CHECK(formatted.find(line) != std::string::npos);
    }
    CPPL_CHECK_EQ(without_whitespace(formatted), without_whitespace(input));
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

// GRAMMAR.md 3.1, 49: the braces of a dependent type hold a type or a
// proposition and open no block. They are closed up in a parameter, in a
// definition's result, nested and in a clause; the braces of a body stay a
// block's, and an unclosed type changes nothing.
CPPL_TEST(the_braces_of_a_dependent_type_open_no_block) {
    const std::string input =
        "@def sum(@Sigma(@Z n) { @N } x,@Sigma( @Z n ){@N} y) : @Sigma(@Z n) {\n    @N\n}\n"
        "= pair(fst(x)+fst(y),snd(x));\n"
        "law below(@N n,@Subtype(@N k){k<n&&n*k<n} x,@Pi(@N k,@Sized<@Z,k> s){@N} f) proves(value(x)<n);\n"
        "law nested(@Sigma(@Z n){@Sigma(@Z m){@N}} p) proves(same(@Sigma(@Z n){@N},fst(p)));\n"
        "int main(){return 0;}\n";
    const std::string expected = "@def sum(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) : @Sigma(@Z n){@N} = "
                                 "pair(fst(x) + fst(y), snd(x));\n"
                                 "law below(@N n, @Subtype(@N k){k < n && n * k < n} x, @Pi(@N k, @Sized<@Z, k> s)"
                                 "{@N} f)\n"
                                 "    proves (value(x) < n);\n"
                                 "law nested(@Sigma(@Z n){@Sigma(@Z m){@N}} p)\n"
                                 "    proves (same(@Sigma(@Z n){@N}, fst(p)));\n"
                                 "int main() {\n"
                                 "    return 0;\n"
                                 "}\n";
    CPPL_CHECK_EQ(format_text(input), expected);
    CPPL_CHECK_EQ(format_text(expected), expected);
    const std::string unclosed = "@def left(@Sigma(@Z n) { @N x) : @Z = fst(x);\n";
    CPPL_CHECK_EQ(without_whitespace(format_text(unclosed)), without_whitespace(unclosed));
}

// GRAMMAR.md 3.1, 49: C++ reads the `>` that closes a type's arguments and a
// `=` after it as one operator, C++L as two tokens, and the `=` is spaced as
// after any other type. A comparison that ends in `=` stays whole, and a type
// that nothing closes changes nothing.
CPPL_TEST(an_equals_sign_joined_to_the_arguments_of_a_type_is_spaced) {
    const std::string input = "@def same(@Seq<@Z> s):@Seq<@Z>=s;\n"
                              "@def nested(@Seq<@Seq<@Z>> s):@Seq<@Seq<@Z>>=s;\n"
                              "@def deep(@Seq<@Seq<@Seq<@Z>>> s):@Seq<@Seq<@Seq<@Z>>>=s;\n"
                              "@def mapped(@Map<@Z,@Fn<@N,@Z>> m) : @Map<@Z,@Fn<@N,@Z>>= m;\n"
                              "@def small(@N n,@Fin<n+@N(1)> i):@Fin<n+@N(1)>=i;\n"
                              "@lift speed(Moving l):@Seq<@Z>=once(l);\n"
                              "@def least(@Z a,@Z b):@Prop=a>=b;\n"
                              "law bound(@Seq<@Z> s) proves(s==s){let t:@Seq<@Z>=s;let u:@Seq<@Seq<@Z>>=w;}\n";
    const std::string expected = "@def same(@Seq<@Z> s) : @Seq<@Z> = s;\n"
                                 "@def nested(@Seq<@Seq<@Z>> s) : @Seq<@Seq<@Z>> = s;\n"
                                 "@def deep(@Seq<@Seq<@Seq<@Z>>> s) : @Seq<@Seq<@Seq<@Z>>> = s;\n"
                                 "@def mapped(@Map<@Z, @Fn<@N, @Z>> m) : @Map<@Z, @Fn<@N, @Z>> = m;\n"
                                 "@def small(@N n, @Fin<n + @N(1)> i) : @Fin<n + @N(1)> = i;\n"
                                 "@lift speed(Moving l) : @Seq<@Z> = once(l);\n"
                                 "@def least(@Z a, @Z b) : @Prop = a >= b;\n"
                                 "law bound(@Seq<@Z> s)\n"
                                 "    proves (s == s)\n"
                                 "{\n"
                                 "    let t : @Seq<@Z> = s;\n"
                                 "    let u : @Seq<@Seq<@Z>> = w;\n"
                                 "}\n";
    CPPL_CHECK_EQ(format_text(input), expected);
    CPPL_CHECK_EQ(format_text(expected), expected);
    const std::string unclosed = "@def left(@Seq<@Z s) : @Prop = a >= b;\n";
    CPPL_CHECK(format_text(unclosed).ends_with(" >= b;\n"));
}

// GRAMMAR.md 49: C++98 reads the `>>` that closes two lists of template
// arguments as a shift and the `<:` of `<::` as a `[`. Where the source keeps
// them apart one space does, in ordinary C++, a refinement and a clause; where
// it joins them they stay joined.
CPPL_TEST(a_space_between_angle_brackets_is_kept) {
    const std::string input =
        "std::vector<std::vector<int> >rows;\n"
        "std::vector<std::vector<std::vector<int>\t>\n>cubes;\n"
        "std::vector<  ::std::string >names;\n"
        "std::vector<std::vector<int>>joined;\n"
        "std::vector<::std::string>others;\n"
        "type Held = int where(known<std::vector<int>  >(self));\n"
        "verified int f(int x) expects(known<std::vector<int>  >(x)&&known<  ::std::string>(x));\n";
    const std::string expected = "std::vector<std::vector<int> > rows;\n"
                                 "std::vector<std::vector<std::vector<int> > > cubes;\n"
                                 "std::vector< ::std::string> names;\n"
                                 "std::vector<std::vector<int>> joined;\n"
                                 "std::vector<::std::string> others;\n"
                                 "type Held = int where (known<std::vector<int> >(self));\n"
                                 "verified int f(int x)\n"
                                 "    expects (known<std::vector<int> >(x) && known< ::std::string>(x));\n";
    CPPL_CHECK_EQ(format_text(input), expected);
    CPPL_CHECK(document_result(expected).edits.empty());
}

// The body of a mathematical definition is laid out as C++ around its
// connectives: no `>` of a connective closes a template list clang-format
// guessed (`i<size(w) ==>`), and operators before one stay operators.
CPPL_TEST(connectives_in_a_definition_body_are_kept_whole_and_spaced) {
    const std::string input = "@def pw(@Type T,@N n) : @Prop = forall(@Sized<T, n> v, @Sized<T, n> w, @N i) "
                              "{ i<size(v)&&i<size(w)==>v[i]==w[i] };\n"
                              "@def ordered(@Z a,@Z b,@Z c) : @Prop = a<b&&b<c==>a<c;\n"
                              "@def same(@Z a,@Z b) : @Prop = a*b==b*a<==>a<b||b<=a;\n"
                              "// a comment keeps a<==>b and a==>b\n"
                              "int main() { const char* s = \"x==>y\"; return s[0] == 0 ? 1 : 0; }\n";
    const std::string formatted = format_text(input);
    CPPL_CHECK(formatted.find("i < size(v) && i < size(w) ==> v[i] == w[i]") != std::string::npos);
    CPPL_CHECK(formatted.find("@def ordered(@Z a, @Z b, @Z c) : @Prop = a < b && b < c ==> a < c;\n") !=
               std::string::npos);
    CPPL_CHECK(formatted.find("@def same(@Z a, @Z b) : @Prop = a * b == b * a <==> a < b || b <= a;\n") !=
               std::string::npos);
    CPPL_CHECK(formatted.find("// a comment keeps a<==>b and a==>b\n") != std::string::npos);
    CPPL_CHECK(formatted.find("    const char* s = \"x==>y\";\n") != std::string::npos);
    CPPL_CHECK_EQ(without_whitespace(formatted), without_whitespace(input));
    CPPL_CHECK_EQ(format_text(formatted), formatted);
}

// GRAMMAR.md 49: clang-format closes a quantifier that stands beside another
// proposition or within one up as a call and a braced list, so the body that
// holds it is kept as written, from its first word to its `;`. What stands
// before and after it is laid out, by the room its first line takes, and so is a
// body that is one quantified proposition.
CPPL_TEST(a_definition_whose_quantifier_is_not_its_whole_body_keeps_that_body) {
    const std::string group = "(forall(T a, T b) { f(a, b)==f(b,a) } &&\n"
                              "       exists (T a) { a == e }) &&\n\n   holds(T,f) ;";
    const std::string within = "both(T, forall(T a) { a==a });";
    const std::string implied = "forall(T a) { a==e } ==> e==e;";
    const std::string nested = "forall(T a) { exists(T b) { a==b } };";
    const std::string wide = "holds(T, one_more_name_that_takes_its_room) && (forall(T a) { a == e } &&\n"
                             "    exists(T a) { a == e });";
    const std::string input =
        "@def group(@Type T,@Fn<T,T,T> f,T e):@Prop=" + group + "\n@def within(@Type T):@Prop=\n  " + within +
        "\n@def implied(@Type T,T e)\n  :@Prop=" + implied + "\n@def nested(@Type T):@Prop=" + nested +
        "\n@def wide(@Type T,@Fn<T,T,T> f,T e):@Prop=" + wide +
        "\n@def only(@Type T,T e):@Prop=forall(T a){a==e};int  after;\n";
    const std::string formatted =
        "@def group(@Type T, @Fn<T, T, T> f, T e) : @Prop = " + group + "\n@def within(@Type T) : @Prop = " + within +
        "\n@def implied(@Type T, T e) : @Prop = " + implied + "\n@def nested(@Type T) : @Prop = " + nested +
        "\n@def wide(@Type T, @Fn<T, T, T> f, T e)\n    : @Prop = " + wide +
        "\n@def only(@Type T, T e) : @Prop = forall(T a) { a == e };\nint after;\n";
    CPPL_CHECK_EQ(format_text(input), formatted);
    CPPL_CHECK(document_result(formatted).edits.empty());
    const std::string unfinished = "@def open(@Type T) : @Prop = (forall(T a) { a == a }";
    CPPL_CHECK_EQ(without_whitespace(format_text(unfinished)), without_whitespace(unfinished));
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
