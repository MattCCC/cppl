// Formatter tests (formatter_test): the productions of GRAMMAR.md no other file
// here lays out. Each fixture writes them without a space or a line break that
// is not needed; format/format_meaning.sh checks that they still mean the same.

#include "cppl/testing/test.hpp"
#include "formatter_test_support.hpp"

#include <string>

using namespace formatter_test_detail;

using namespace cppl;

#ifdef CPPL_TEST_FIXTURES_DIR
// GRAMMAR.md 8 and 38. A constructor, a destructor, operators, a conversion
// function and a pure virtual function: the clauses follow the declarator, and
// a mem-initializer and `= 0` stand on the line of the last one. An entry value
// (13) is a call.
CPPL_TEST(special_member_functions_with_contracts_are_laid_out) {
    const std::string formatted = formatted_once(unformatted_fixture("productions"));
    CPPL_CHECK(formatted.contains("    verified explicit Gauge(unsigned start)\n"
                                  "        expects (start < 10u)\n"
                                  "        ensures (level == start) : level(start) {}\n"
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
