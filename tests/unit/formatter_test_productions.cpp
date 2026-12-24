// Formatter tests (formatter_test): the productions of GRAMMAR.md no other file
// here lays out. Each fixture writes them without a space or a line break that
// is not needed; format/format_meaning.sh checks that they still mean the same.

#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <cstddef>
#include <string>

using namespace formatter_test_detail;

using namespace cppl;

// GRAMMAR.md 38. The mem-initializers of a constructor begin a line of their own
// below its clauses, indented as these are, and its body begins one at the
// declaration, as every contracted body does.
CPPL_TEST(mem_initializers_and_the_body_behind_them_begin_a_line) {
    CPPL_CHECK_EQ(formatted_once("struct Span {\n"
                                 "verified explicit Span(unsigned n)expects(n<10u)ensures(length==n)"
                                 ":length(n),used{0u}{}\n"
                                 "verified Span()ensures(length==1u):Span(1u){used=0u;}\n"
                                 "verified Span(int n)\n"
                                 "    expects (n < 10)\n"
                                 "    ensures (length == n) : length(n),\n"
                                 "                            used(0u) {\n"
                                 "}\n"
                                 "    verified Span(char n)\n"
                                 "        expects (n > 'a')\n"
                                 "\n"
                                 "        : length(1u), used(0u)\n"
                                 "    {\n"
                                 "    }\n"
                                 "};\n"),
                  "struct Span {\n"
                  "    verified explicit Span(unsigned n)\n"
                  "        expects (n < 10u)\n"
                  "        ensures (length == n)\n"
                  "        : length(n), used{0u}\n"
                  "    {}\n"
                  "    verified Span()\n"
                  "        ensures (length == 1u)\n"
                  "        : Span(1u)\n"
                  "    {\n"
                  "        used = 0u;\n"
                  "    }\n"
                  "    verified Span(int n)\n"
                  "        expects (n < 10)\n"
                  "        ensures (length == n)\n"
                  "        : length(n), used(0u)\n"
                  "    {}\n"
                  "    verified Span(char n)\n"
                  "        expects (n > 'a')\n"
                  "        : length(1u), used(0u)\n"
                  "    {}\n"
                  "};\n");
}

// They share their line where they fit on it with a `{}` behind them, by the
// column at which it begins, and stand on a line each where they do not.
CPPL_TEST(mem_initializers_share_a_line_they_fit_on) {
    const std::string head = "struct Span {\n"
                             "    verified Span(unsigned n)\n"
                             "        expects (n < 10u)\n"
                             "        : length(" +
                             std::string(90, 'x');
    const auto check = [&](const std::string& body) {
        const std::string sharing = head + "), used(n)\n" + body + "};\n";
        CPPL_CHECK_EQ(sharing.find('\n', head.size()) - sharing.rfind('\n', head.size()) - 1, std::size_t{117});
        CPPL_CHECK_EQ(formatted_once(sharing), sharing);
        const std::string apart = head + "),\n          used(no)\n" + body + "};\n";
        CPPL_CHECK_EQ(formatted_once(head + "), used(no)\n" + body + "};\n"), apart);
        CPPL_CHECK_EQ(formatted_once(apart), apart);
    };
    check("    {}\n");
    check("    {\n        use();\n    }\n");
}

// What stands between them keeps its place: a comment on the line of the last
// clause, of an initializer or of the body's brace stays on that line, and those
// of the body's first lines are aligned with one behind its brace.
CPPL_TEST(comments_around_mem_initializers_keep_their_lines) {
    const std::string canonical = "struct Span {\n"
                                  "    verified Span(int n)\n"
                                  "        expects (n > 0) // positive\n"
                                  "        // of the caller's\n"
                                  "        : length(n) /* first */, // the length\n"
                                  "          used(0)                // nothing\n"
                                  "    {                // why\n"
                                  "        used += n;   // all of it\n"
                                  "        length += n; // twice\n"
                                  "    }\n"
                                  "    verified Span()\n"
                                  "        ensures (length == 0) /* empty */\n"
                                  "        : length(0) /* nothing */\n"
                                  "    {}\n"
                                  "};\n";
    CPPL_CHECK_EQ(formatted_once(canonical), canonical);
    CPPL_CHECK_EQ(formatted_once("struct Span {\n"
                                 "verified Span(int n) expects(n>0) // positive\n"
                                 "// of the caller's\n"
                                 ":length(n) /* first */, // the length\n"
                                 "used(0) // nothing\n"
                                 "{ // why\n"
                                 "used+=n; // all of it\n"
                                 "length+=n; // twice\n"
                                 "}\n"
                                 "verified Span() ensures(length==0) /* empty */ : length(0) /* nothing */ {}\n"
                                 "};\n"),
                  canonical);

    // A brace in the first column below a line comment: the comment ends above it.
    const std::string head = "struct Span {\n"
                             "    verified Span(int n)\n"
                             "        expects (n > 0)\n"
                             "        : length(n) // the length\n";
    const std::string lower = head + "{\n    used += n;\n    }\n};\n";
    CPPL_CHECK_EQ(format_ranges_text(lower, {{0, lower.size()}}), head + "    {\n        used += n;\n    }\n};\n");
}

// A range that reaches the clauses, or the whitespace before the brace, puts the
// body where a document's layout does; one that reaches neither leaves it.
CPPL_TEST(a_range_lays_out_a_constructors_body_with_its_clauses) {
    const std::string head = "struct S {\n"
                             "    int v;\n"
                             "    verified S(int a)\n";
    const std::string joined = head + "        expects (a > 0) : v(a){}\n    int  w;\n};\n";
    const std::string laid_out = head + "        expects (a > 0)\n        : v(a)\n    {}\n    int  w;\n};\n";
    CPPL_CHECK_EQ(format_ranges_text(joined, {{joined.find("expects"), 3}}), laid_out);
    const std::string brace_behind = head + "        expects (a > 0)\n        : v(a) {}\n    int  w;\n};\n";
    CPPL_CHECK_EQ(format_ranges_text(brace_behind, {{brace_behind.find(" {}"), 1}}), laid_out);
    CPPL_CHECK_EQ(format_ranges_text(brace_behind, {{brace_behind.find("w;"), 1}}),
                  head + "        expects (a > 0)\n        : v(a) {}\n    int w;\n};\n");
}

// GRAMMAR.md 38 to 40. The clauses stand one level in from the line their
// declaration begins on, and so does the declaration below its template header:
// in a class a level deeper than in a namespace, whatever attributes its head
// has. clang-format says where that line begins; it takes a namespace with a GNU
// attribute for a block, and indents what an `export` block holds.
CPPL_TEST(clauses_follow_the_line_of_their_declaration) {
    const std::string canonical = "namespace [[deprecated(\"old\")]] a {\n"
                                  "verified int f(int x)\n"
                                  "    ensures (result == x)\n"
                                  "{\n"
                                  "    return x;\n"
                                  "}\n"
                                  "law same(int x)\n"
                                  "    proves (x == x);\n"
                                  "proof known(int x)\n"
                                  "    proves (x == x)\n"
                                  "{\n"
                                  "    refl;\n"
                                  "}\n"
                                  "} // namespace a\n"
                                  "inline namespace [[gnu::abi_tag(\"b\"), deprecated]] b {\n"
                                  "struct Kept {\n"
                                  "    template <class T>\n"
                                  "    verified T held(T x)\n"
                                  "        ensures (result == x)\n"
                                  "    {\n"
                                  "        return x;\n"
                                  "    }\n"
                                  "};\n"
                                  "} // namespace b\n"
                                  "namespace c __attribute__((visibility(\"default\"))) {\n"
                                  "    verified int h(int x)\n"
                                  "        ensures (result == x);\n"
                                  "} // namespace c\n"
                                  "export {\n"
                                  "    verified int e(int x)\n"
                                  "        ensures (result == x);\n"
                                  "}\n";
    CPPL_CHECK_EQ(formatted_once(canonical), canonical);
    CPPL_CHECK_EQ(formatted_once("namespace [[deprecated(\"old\")]] a{\n"
                                 "verified int f(int x)ensures(result==x){return x;}\n"
                                 "law same(int x)proves(x==x);\n"
                                 "proof known(int x)proves(x==x){refl;}\n"
                                 "} // namespace a\n"
                                 "inline namespace [[gnu::abi_tag(\"b\"),deprecated]] b{\n"
                                 "struct Kept{\n"
                                 "template<class T>verified T held(T x)ensures(result==x){return x;}\n"
                                 "};\n"
                                 "} // namespace b\n"
                                 "namespace c __attribute__((visibility(\"default\"))){\n"
                                 "verified int h(int x)ensures(result==x);\n"
                                 "} // namespace c\n"
                                 "export{\n"
                                 "verified int e(int x)ensures(result==x);\n"
                                 "}\n"),
                  canonical);
    CPPL_CHECK(style_diagnostics(canonical).empty());
}

// A header over several lines has the declaration on one of its own, at the
// column of the header's first line, also where clang-format would join the
// declaration to the last one: a comment alone parts these.
CPPL_TEST(a_declaration_below_a_long_template_header_stands_at_its_first_line) {
    const std::string header = "    template <class First, class Second, class Third, class Fourth, class Fifth, class "
                               "Sixth, class Seventh,\n"
                               "              class Eighth>";
    const std::string laid_out = "struct Kept {\n" + header +
                                 "\n"
                                 "    verified First held(First x)\n"
                                 "        ensures (result == x);\n"
                                 "};\n";
    CPPL_CHECK_EQ(formatted_once(laid_out), laid_out);
    const std::string joined = "struct Kept {\n" + header + " verified First held(First x) ensures(result==x);\n};\n";
    CPPL_CHECK_EQ(formatted_once(joined), laid_out);

    const std::string commented = "struct Kept {\n"
                                  "    template <class T /* of the value\n"
                                  "                         that is held */>";
    const std::string apart = commented + "\n    verified T held(T x)\n        ensures (result == x);\n};\n";
    CPPL_CHECK_EQ(formatted_once(apart), apart);
    CPPL_CHECK_EQ(formatted_once(commented + " verified T held(T x)ensures(result==x);\n};\n"), apart);
}

// A declaration begins with its first specifier or attribute: the template header
// stands above that one, and where the line breaks before `verified`, the clauses
// are still indented from the line on which the declaration begins.
CPPL_TEST(a_declaration_begins_with_its_specifiers) {
    const std::string reason = "[[deprecated(\"a rather long reason for which nobody ought to use the function that "
                               "follows\")]] [[nodiscard(\n"
                               "    \"and another one as long\")]] verified int\n";
    const std::string laid_out = "template <class T>\n"
                                 "static verified T held(T x)\n"
                                 "    ensures (result == x);\n" +
                                 reason +
                                 "g(int x)\n"
                                 "    ensures (result == x)\n"
                                 "{\n"
                                 "    return x;\n"
                                 "}\n";
    CPPL_CHECK_EQ(formatted_once(laid_out), laid_out);
    CPPL_CHECK_EQ(formatted_once("template <class T> static verified T held(T x) ensures(result==x);\n" + reason +
                                 "g(int x) ensures(result==x){return x;}\n"),
                  laid_out);
    CPPL_CHECK(style_diagnostics(laid_out).empty());
}

#ifdef CPPL_TEST_FIXTURES_DIR
// GRAMMAR.md 8 and 38. A constructor, a destructor, operators, a conversion
// function and a pure virtual function: the clauses follow the declarator, a
// mem-initializer the clauses, and `= 0` stands on the line of the last one. An
// entry value (13) is a call.
CPPL_TEST(special_member_functions_with_contracts_are_laid_out) {
    const std::string formatted = formatted_once(unformatted_fixture("productions"));
    CPPL_CHECK(formatted.contains("    verified explicit Gauge(unsigned start)\n"
                                  "        expects (start < 10u)\n"
                                  "        ensures (level == start)\n"
                                  "        : level(start)\n"
                                  "    {}\n"
                                  "    verified ~Gauge()\n"
                                  "        expects (level <= 10u)\n"
                                  "        ensures (old(level) <= 10u)\n"
                                  "    {}\n"
                                  "    verified unsigned operator[](unsigned index) const\n"
                                  "        expects (index < 10u && level < 10u)\n"
                                  "        ensures (result == level + index)\n"
                                  "    {\n"));
    CPPL_CHECK(formatted.contains("    verified void operator()(unsigned amount)\n"
                                  "        expects (level < 5u && amount < 5u)\n"
                                  "        ensures (level == old(level) + amount)\n"
                                  "    {\n"));
    CPPL_CHECK(formatted.contains("    verified explicit operator unsigned() const\n"
                                  "        ensures (result == level)\n"
                                  "    {\n"));
    CPPL_CHECK(formatted.contains("    virtual ~Shape() = default;\n"
                                  "    virtual verified unsigned sides() const\n"
                                  "        ensures (result >= 3u) = 0;\n"));
    CPPL_CHECK(formatted.contains("    verified bool operator==(const Slot& other) const\n"
                                  "        ensures (result <==> count == other.count)\n"
                                  "    {\n"));
}

// GRAMMAR.md 6 and 16.1. A body that is a `try` block follows the clauses as it
// follows a declarator in C++. A validation is a call, and an invariant of a
// function a clause.
CPPL_TEST(a_try_block_a_validation_and_an_invariant_of_a_function_are_laid_out) {
    const std::string formatted = formatted_once(unformatted_fixture("productions"));
    CPPL_CHECK(formatted.contains("verified unsigned caught(unsigned value)\n"
                                  "    ensures (result <= 8u) try { return throwing(value); } catch (int) {\n"
                                  "    return 8u;\n"
                                  "}\n"));
    CPPL_CHECK(formatted.contains("    if (validate<Percentage>(raw)) {\n"
                                  "        Percentage p = raw;\n"
                                  "        return p;\n"
                                  "    }\n"));
    CPPL_CHECK(formatted.contains("verified void set_limit(unsigned& x)\n"
                                  "    invariant (x <= 20u)\n"
                                  "{\n"));
}

// GRAMMAR.md 5.6 to 5.8. An induction without arms is a statement of its proof,
// and a contradiction, a split with omitted cases and a decomposition are
// statements of a verified body. What follows `by` is kept as written (49).
CPPL_TEST(statements_on_a_path_and_an_induction_without_arms_are_laid_out) {
    const std::string formatted = formatted_once(unformatted_fixture("productions"));
    CPPL_CHECK(formatted.contains("    proves (x == x)\n"
                                  "{\n"
                                  "    induction x;\n"
                                  "}\n"));
    CPPL_CHECK(formatted.contains("    if (x >= 5u)\n"
                                  "        contradiction none;\n"
                                  "    if (x >= 6u) {\n"
                                  "        contradiction same(x);\n"
                                  "    }\n"
                                  "    return x;\n"));
    CPPL_CHECK(formatted.contains("    cases f {\n"
                                  "        Flag::on => {\n"
                                  "        }\n"
                                  "\n"
                                  "        omit Flag::off by contradiction  none;\n"
                                  "\n"
                                  "        omit unnamed by contradiction same( 0u );\n"
                                  "    }\n"
                                  "    return 0;\n"));
    CPPL_CHECK(formatted.contains("    decompose s {\n"
                                  "        components(count) => {\n"
                                  "        }\n"
                                  "    }\n"
                                  "    return s.count;\n"));
}

// GRAMMAR.md 39. A constraint of a template stands below the header or below the
// declarator, as in C++, before the clauses; an explicit instantiation is C++.
CPPL_TEST(constraints_and_explicit_instantiations_are_laid_out) {
    const std::string formatted = formatted_once(unformatted_fixture("template_productions"));
    CPPL_CHECK(formatted.contains("template <class T>\n"
                                  "    requires(sizeof(T) == 4)\n"
                                  "verified T in_the_header(T x)\n"
                                  "    ensures (result == x)\n"
                                  "{\n"));
    CPPL_CHECK(formatted.contains("template <Word T>\n"
                                  "verified T after_the_declarator(T x)\n"
                                  "    requires(sizeof(T) <= 8)\n"
                                  "    expects (x == x)\n"
                                  "    ensures (result == x)\n"
                                  "{\n"));
    CPPL_CHECK(formatted.contains("    verified T get() const\n"
                                  "        requires Word<T>\n"
                                  "        ensures (result == value)\n"
                                  "    {\n"));
    CPPL_CHECK(formatted.contains("template struct Cell<unsigned>;\n"
                                  "extern template struct Cell<int>;\n"
                                  "template unsigned in_the_header<unsigned>(unsigned);\n"));
}

// GRAMMAR.md 3.1. A collection by its elements, an empty one, a family of types
// and a function are terms: their braces open no block.
CPPL_TEST(collection_literals_families_and_functions_are_terms) {
    const std::string formatted = formatted_once(unformatted_fixture("math_terms"));
    CPPL_CHECK(formatted.contains("    proves (size(@Seq<T>{a, b}) == @N(2));\n"));
    CPPL_CHECK(formatted.contains("    proves (@Seq<T>{a, b}[@N(1)] == b);\n"));
    CPPL_CHECK(formatted.contains("    proves (!contains(@Set<@Z>{}, x) && !contains(@Map<@Z, @N>{}, x));\n"));
    CPPL_CHECK(formatted.contains("@def nothing(@Type T) : @Seq<T> = {};\n"));
    CPPL_CHECK(formatted.contains("    exact family_reflexive(family(@N k) { @Sized<@Z, k> }, n, x);\n"));
    CPPL_CHECK(formatted.contains("    exact applied(lambda(@Z x) { x + @Z(1) }, a);\n"));
}
#endif

// GRAMMAR.md 32. Resources and observations are calls in a predicate.
CPPL_TEST(resources_and_observations_are_laid_out_as_calls) {
    CPPL_CHECK_EQ(formatted_once("verified void moves(int*p,int*q) "
                                 "expects(owns(p)&&disjoint(p,1,q,1)&&!aliases( p,q )) "
                                 "ensures(alive( p )&&(p!=nullptr==>readable(p))){}\n"
                                 "verified int&pick(int&a) ensures(borrows(result,a)){return a;}\n"),
                  "verified void moves(int* p, int* q)\n"
                  "    expects (owns(p) && disjoint(p, 1, q, 1) && !aliases(p, q))\n"
                  "    ensures (alive(p) && (p != nullptr ==> readable(p)))\n"
                  "{}\n"
                  "verified int& pick(int& a)\n"
                  "    ensures (borrows(result, a))\n"
                  "{\n"
                  "    return a;\n"
                  "}\n");
}
