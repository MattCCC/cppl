// SPEC: FORALL-003
// The formal connectives of a clause written in C++ syntax (GRAMMAR.md 29, 33):
// `&&` over `||` over `==>` over `<==>`, `==>` to the right, `<==>` not
// associative, and the C++ operators looser than `||` refused in an operand.
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/projection.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace {
using Kind = cppl::source::ProjectionKind;
using Shape = cppl::source::ProjectionShape;

struct Projected {
    std::vector<cppl::diagnostics::Diagnostic> diagnostics;
    std::vector<Shape> shapes;
    std::string analysis;
    bool recognized = false;
};

Projected project(const std::string& source) {
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(source, "connectives.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    const auto projection = cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});
    Projected result{projection.diagnostics, {}, projection.analysis, !engine.has_errors()};
    for (const auto& probe : projection.proposition_probes)
        result.shapes.push_back(probe.shape);
    return result;
}

// The one diagnostic of a refused proposition, its category, text and column.
// A grammar rule of the connectives refuses a malformed construct.
bool refused(const Projected& projected, std::string_view message, std::size_t column,
             cppl::diagnostics::Category category = cppl::diagnostics::Category::CpplSyntax) {
    return projected.recognized && projected.diagnostics.size() == 1 &&
           projected.diagnostics.front().category == category &&
           projected.diagnostics.front().message.find(message) != std::string::npos &&
           projected.diagnostics.front().location.line == 1 &&
           projected.diagnostics.front().location.column == static_cast<std::uint32_t>(column);
}

// The 1-based column of the n-th occurrence (from 0) of `text` in `source`.
std::size_t column_of(std::string_view source, std::string_view text, std::size_t occurrence = 0) {
    std::size_t at = source.find(text);
    for (std::size_t i = 0; i < occurrence; ++i)
        at = source.find(text, at + 1);
    return at + 1;
}

bool shaped(const Shape& shape, Kind kind, Kind left, Kind right) {
    return shape.kind == kind && shape.children.size() == 2 && shape.children[0].kind == left &&
           shape.children[1].kind == right;
}
} // namespace

CPPL_TEST(equivalence_does_not_associate_in_a_clause) {
    const std::string chain = "law chain(bool a, bool b, bool c) proves (a <==> b <==> c);\n";
    CPPL_CHECK(refused(project(chain), "'<==>' does not associate", column_of(chain, "<==>", 1)));
    const std::string four = "law four(bool a, bool b, bool c, bool d) proves (a <==> b ==> c <==> d);\n";
    CPPL_CHECK(refused(project(four), "'<==>' does not associate", column_of(four, "<==>", 1)));
    // The refusal reaches every place a proposition stands.
    const std::string body = "law body(bool a) proves (forall (int x) { x == x <==> a <==> true });\n";
    CPPL_CHECK(refused(project(body), "'<==>' does not associate", column_of(body, "<==>", 1)));
    const std::string negated = "law negated(bool a, bool b) proves (!(a <==> b <==> a));\n";
    CPPL_CHECK(refused(project(negated), "'<==>' does not associate", column_of(negated, "<==>", 1)));
    const std::string operand = "law operand(bool a, bool b) proves (a ==> (a <==> b <==> a));\n";
    CPPL_CHECK(refused(project(operand), "'<==>' does not associate", column_of(operand, "<==>", 1)));

    // Parentheses state either grouping, and the shape keeps the written one.
    const auto grouped = project("law left(bool a, bool b, bool c) proves ((a <==> b) <==> c);\n"
                                 "law right(bool a, bool b, bool c) proves (a <==> (b <==> c));\n");
    CPPL_CHECK(grouped.diagnostics.empty());
    CPPL_CHECK_EQ(grouped.shapes.size(), std::size_t{2});
    CPPL_CHECK(shaped(grouped.shapes.at(0), Kind::Equivalence, Kind::Equivalence, Kind::Expression));
    CPPL_CHECK(shaped(grouped.shapes.at(1), Kind::Equivalence, Kind::Expression, Kind::Equivalence));
}

CPPL_TEST(connectives_bind_in_the_specified_order) {
    const auto ordered = project("law order(int x) proves (Eq<int>(x, x) && Eq<int>(x, x) || Eq<int>(x, x) ==> "
                                 "Eq<int>(x, x) <==> Eq<int>(x, x));\n"
                                 "law right(bool a, bool b, bool c) proves (a ==> b ==> c);\n"
                                 "law tighter(bool a, bool b, bool c) proves (a <==> b ==> c);\n"
                                 "law looser(bool a, bool b, bool c) proves (a ==> b <==> c);\n");
    CPPL_CHECK(ordered.diagnostics.empty());
    CPPL_CHECK_EQ(ordered.shapes.size(), std::size_t{4});
    const auto& order = ordered.shapes.at(0);
    CPPL_CHECK(shaped(order, Kind::Equivalence, Kind::Implication, Kind::Equality));
    CPPL_CHECK(shaped(order.children.at(0), Kind::Implication, Kind::Disjunction, Kind::Equality));
    CPPL_CHECK(shaped(order.children.at(0).children.at(0), Kind::Disjunction, Kind::Conjunction, Kind::Equality));
    CPPL_CHECK(shaped(ordered.shapes.at(1), Kind::Implication, Kind::Expression, Kind::Implication));
    CPPL_CHECK(shaped(ordered.shapes.at(2), Kind::Equivalence, Kind::Expression, Kind::Implication));
    CPPL_CHECK(shaped(ordered.shapes.at(3), Kind::Equivalence, Kind::Implication, Kind::Expression));
}

CPPL_TEST(loose_cpp_operators_in_a_connective_operand_need_parentheses) {
    const std::string conditional = "law conditional(bool p, int a, int b) proves (p ==> p ? a == a : b == b);\n";
    CPPL_CHECK(refused(project(conditional), "'?' stands in an operand of '==>'", column_of(conditional, "?")));
    const std::string before = "law before(bool p, int a) proves (p ? a == a : true <==> p);\n";
    CPPL_CHECK(refused(project(before), "'?' stands in an operand of '<==>'", column_of(before, "?")));
    const std::string assigned = "law assigned(int x, bool p) proves (x = 1 ==> p);\n";
    CPPL_CHECK(refused(project(assigned), "'=' stands in an operand of '==>'", column_of(assigned, "= 1")));
    const std::string compound = "law compound(int x, bool p) proves (p ==> x >>= 1);\n";
    CPPL_CHECK(refused(project(compound), "'>>=' stands in an operand of '==>'", column_of(compound, ">>=")));
    // C++ reads `x && p ? a : b` as `(x && p) ? a : b`; a formal `&&` must not
    // read it otherwise.
    const std::string conjoined = "law conjoined(int x, bool p) proves (Eq<int>(x, x) && p ? true : false);\n";
    CPPL_CHECK(refused(project(conjoined), "'?' stands in an operand of '&&'", column_of(conjoined, "?")));

    // Grouped, inside a call, a lambda or a quantifier body, they are C++.
    const auto grouped = project("int f(int v);\n"
                                 "law grouped(bool p, int a, int b) proves (p ==> (p ? a == a : b == b));\n"
                                 "law call(bool p) proves (f(p ? 1 : 2) == f(p ? 1 : 2) ==> p);\n"
                                 "law lambda(bool p) proves ([v = 1]() { return v; }() == 1 ==> p);\n"
                                 "law body(bool p) proves (p ==> forall (int v) { v == (p ? v : v) });\n");
    CPPL_CHECK(grouped.diagnostics.empty());
    CPPL_CHECK_EQ(grouped.shapes.size(), std::size_t{4});
    // Without a formal connective the whole clause is C++ and Clang's to read.
    const auto plain = project("law plain(bool p, bool q) proves (p && q ? true : false);\n");
    CPPL_CHECK(plain.diagnostics.empty());
    CPPL_CHECK(plain.shapes.empty());
}

CPPL_TEST(native_tokens_next_to_canonical_connectives_stay_cpp) {
    const auto native = project("template <bool B> bool accept();\n"
                                "law relations(int a, int b, int c, int d) proves (a < b ==> c > d);\n"
                                "law ordered(int a, int b) proves (a >= b ==> (a <=> b) >= 0);\n"
                                "law shifted(int a) proves (a >> 1 == 0 ==> a < 2);\n"
                                "law operator_id() proves (accept<operator==>() ==> true);\n");
    CPPL_CHECK(native.diagnostics.empty());
    CPPL_CHECK_EQ(native.shapes.size(), std::size_t{4});
    for (const auto& shape : native.shapes)
        CPPL_CHECK(shaped(shape, Kind::Implication, Kind::Expression, Kind::Expression));
    CPPL_CHECK(native.analysis.contains("accept<operator==>()"));
    CPPL_CHECK(native.analysis.contains("(a <=> b) >= 0"));
}

// SPEC: FORALL-001. A quantifier binds a parameter list that is never empty;
// the refusal stands at the quantifier word, wherever the quantifier stands.
CPPL_TEST(an_empty_binder_list_is_refused_at_its_quantifier) {
    const std::string universal = "law all(unsigned x) proves (x == x ==> forall () { x == x });\n";
    CPPL_CHECK(refused(project(universal), "forall requires at least one binder", column_of(universal, "forall")));
    const std::string existential = "law some(unsigned x) proves (exists () { x == x } && x == x);\n";
    CPPL_CHECK(refused(project(existential), "exists requires at least one binder", column_of(existential, "exists")));
    const std::string negated = "law none(unsigned x) proves (!(exists () { x == x }));\n";
    CPPL_CHECK(refused(project(negated), "exists requires at least one binder", column_of(negated, "exists")));
}

// A well-formed proposition outside the modeled fragment is no syntax error:
// the category tells a malformed clause from an unsupported one.
CPPL_TEST(a_well_formed_refusal_keeps_its_semantic_category) {
    const std::string capability = "law cap(int* p, bool b) proves (readable(p) || b);\n";
    CPPL_CHECK(refused(project(capability), "a memory capability combines only with '&&'", 1,
                       cppl::diagnostics::Category::UnsupportedSemantics));
}

// SPEC: FORALL-002
CPPL_TEST(arrow_is_member_access_in_every_clause) {
    // With no formal connective the clause is one C++ expression: no
    // proposition is split at `->` or `<->`, and Clang alone reads the text.
    const std::string legacy = "law imp(bool a, bool b) proves (a -> b);\n"
                               "law iff(bool a, bool b) proves (a <-> b);\n"
                               "law both(int a, int r) proves ((a == 0 -> r == 0) && (a > 0 -> r > 0));\n"
                               "law negated(bool a, bool b) proves (!(a -> b));\n";
    const auto plain = project(legacy);
    CPPL_CHECK(plain.diagnostics.empty());
    CPPL_CHECK(plain.shapes.empty());
    for (const std::string_view text : {"a -> b", "a <-> b", "(a == 0 -> r == 0) && (a > 0 -> r > 0)", "!(a -> b)"})
        CPPL_CHECK(plain.analysis.contains(text));

    // Beside a connective `->` is member access on either side, grouped or not.
    const auto members = project("struct Node { bool ready; Node* next; };\n"
                                 "law guarded(Node* p) proves (p != nullptr ==> p->ready);\n"
                                 "law chained(Node* p) proves (p->next->ready ==> !p->ready <==> p->ready);\n"
                                 "law grouped(Node* p) proves ((p->ready) && (!p->ready) ==> (p->next->ready));\n");
    CPPL_CHECK(members.diagnostics.empty());
    CPPL_CHECK_EQ(members.shapes.size(), std::size_t{3});
    CPPL_CHECK(shaped(members.shapes.at(0), Kind::Implication, Kind::Expression, Kind::Expression));
    CPPL_CHECK(shaped(members.shapes.at(1), Kind::Equivalence, Kind::Implication, Kind::Expression));
    CPPL_CHECK(shaped(members.shapes.at(1).children.at(0), Kind::Implication, Kind::Expression, Kind::Expression));
    CPPL_CHECK(shaped(members.shapes.at(2), Kind::Implication, Kind::Expression, Kind::Expression));
    CPPL_CHECK(members.analysis.contains("p->ready"));
    CPPL_CHECK(members.analysis.contains("p->next->ready"));
}
